module
public import Ramsey.AdaptiveCode.StrengthGoal
public import Ramsey.AdaptiveCode.View
public import Ramsey.AdaptiveCode.FeatureCount
public import Ramsey.AdaptiveCode.Pcr

/-! # Applications of the simultaneous event -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {V : Type} [Fintype V] {m r : ℕ} {ε : ℝ} {K : Family (Fin (3*m)) V}

omit [Fintype V] in
lemma Approx.extend {ι F : Type} [Field F] {W : ι → Submodule F (V → F)}
    {g : ι → V → F} {e t e' t' : ℕ}
    (a : Approx W e t g) (he : e ≤ e') (ht : t ≤ t') : Approx W e' t' g := by
  obtain ⟨B,hB,h⟩ := a
  refine ⟨B,hB.trans_le ht,?_⟩
  intro i hi
  obtain ⟨f,hf,E,hE,hg⟩ := h i hi
  exact ⟨f,hf,E,hE.trans he,hg⟩

lemma HardOn.products (h : HardOn K m r) (a : ScaleOK ε m r)
    (hn : Fintype.card V = 2^m) : ProductBound K ε := by
  intro F C _ _ W D hw hd hp
  have hw' : ∀ i, Module.finrank F (W i) ≤ 2^r := fun i =>
    by exact_mod_cast (hw i).trans (a.ranks hn)
  by_contra! hb
  have hs : Fintype.card C ≤ 2^(1024*r^2) := by exact_mod_cast hb.trans (a.count hn)
  exact (h F W hw').2 C D hs
    (fun c => (hd c).extend (Nat.floor_le_of_le (a.err hn)) (Nat.ceil_le.mpr a.rows)) hp

omit [Fintype V] in
lemma Polynomial.mono {ι ξ F : Type} [Field F] {L : Family ι V} {z : ι → ξ → V → F}
    {p : MvPolynomial (ι × ξ) F} {b b' : ℕ} (h : Polynomial L z b p) (hb : b ≤ b') :
    Polynomial L z b' p := by
  induction h with
  | input h => exact .input h
  | linear x y _ _ h₁ h₂ => exact .linear x y h₁ h₂
  | times i j _ hd ih => exact .times i j ih (hd.trans_le hb)

omit [Fintype V] in
lemma HardOn.operand (h : HardOn K m r) (a : ScaleOK ε m r)
    {F ξ : Type} [Field F] {z : Fin (3*m) → ξ → V → F} {d : ℕ}
    (hw : ∀ i, Module.finrank F (featureSpace (z i) d) ≤ 2^r) :
    ¬ Polynomial K z (ceilingRows ε (3*m) * (d+1)) 1 := by
  intro hp
  have h' := polynomial K z d (16*r) 1
    (hp.mono (Nat.mul_le_mul_right _ (Nat.ceil_le.mpr a.rows)))
  rw [read_one] at h'
  exact (h F _ hw).1 h'

lemma HardOn.degree (h : HardOn K m r) (a : ScaleOK ε m r)
    (hn : Fintype.card V = 2^m) : DegreeBound K ε := by
  intro F ξ _ z d hw
  exact h.operand a fun i => by exact_mod_cast (hw i).trans (a.ranks hn)

lemma ProductBound.pcr (h : ProductBound K ε) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hn : Fintype.card V = 2^m) : PcrBound K ε := by
  intro F _ C hp
  by_cases hbig : ∃ c ∈ C, ceilingRows ε (3*m) ≤ #{i | big (budgetErrors ε (Fintype.card V)) c i}
  · exact .inr hbig
  push Not at hbig
  have hn' : 1 ≤ (Fintype.card V:ℝ) := by
    rw [hn]; push_cast; exact one_le_pow₀ (by norm_num)
  have he : 1 ≤ budgetErrors ε (Fintype.card V) := Nat.le_floor
    (by simpa using Real.one_le_rpow hn' (sub_nonneg.mpr hε'))
  let W := Submodule.span F ({1} : Set (V → F))
  have hr : Module.finrank F W ≤ 1 := by
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
    exact (finrank_span_singleton (K := F) (v := (1 : V → F)) one_ne_zero).le
  have hw : (Module.finrank F W:ℝ) ≤ (Fintype.card V:ℝ)^(rate ε) :=
    (show (Module.finrank F W:ℝ) ≤ 1 by exact_mod_cast hr).trans
      (Real.one_le_rpow hn' (by unfold rate; positivity))
  left
  simpa only [Fintype.card_coe] using h F C (fun _ => W) (pcrDict F C)
    (fun _ => hw) (pcr_approx F he hbig) (pcr_derive hp)

theorem strength : StrengthGoal := by
  intro ε hε hε' C
  obtain ⟨L,hL,hf⟩ := featureRate_all C (ε/4096) (by positivity)
  refine ⟨L,hL,?_⟩
  filter_upwards [scaleOK hε hε'] with m h
  intro V _ _ hn
  refine across_bound h hn ?_
  intro K hb _
  have hp := hb.products h hn
  refine ⟨hp,hb.degree h hn,?_,hp.pcr hε hε' hn⟩
  intro F ξ _ _ z hz
  exact hb.operand h fun i => hf m (z i) hz

end Ramsey.AdaptiveCode
