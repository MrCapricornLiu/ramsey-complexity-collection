module
public import Ramsey.Transversal.PrefixStep

/-! # Compressing the residual measures to lists -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Trim

variable {I V : Type} [Fintype I] [Fintype V] {m r t K : ℕ} {δ ρ u : ℝ}
  {D : I → I → V → V → Prop} {w : I → V → ℝ} {S : Finset I} {i : I}

variable {c : ℝ} {M L : ℕ} {g : BitsGraph V}

lemma pair_unit {p q : V → ℝ} (hp : Dist K p) (hq : Dist K q) (E : V → V → Prop) :
    pair E p q ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun x _ => mul_nonneg (hp.2 x).1 (sum_nonneg fun y _ =>
    mul_nonneg (hq.2 y).1 (flag_box _).1)),?_⟩
  apply le_trans _ (av_const hp 1).le
  exact av_mono hp (fun _ => (av_mono hq (fun _ => (flag_box _).2)).trans (av_const hq 1).le)

lemma unscale {p q : V → ℝ} (hp : 0 < mass p) (hq : 0 < mass q) (E : V → V → Prop) :
    pair E p q = mass p * mass q * pair E (normalize p) (normalize q) := by
  unfold pair
  simp_rw [av_scale hq]
  rw [av_mul,av_scale hp]
  ring

namespace Setup
variable (Q : Setup D K r t ρ δ u)
include Q

lemma pair_later (h : State D S w ρ) (ht : erased S ≤ t) (hu : 0 < u)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    pair (D i j) (normalize (w i)) (normalize (w j)) ≤ density (D i j) + 3*u := by
  have hi' := Q.amount h ht hi
  have hj' := Q.amount h ht hj
  have h1 : 1-2*u ≤ mass (w i)*mass (w j) := by
    apply le_trans _ (mul_le_mul hi'.1 hj'.1 (by linarith [Q.small]) (by linarith [hi'.2.1]))
    nlinarith [sq_nonneg u]
  have h2 := (h.both i hi j hj hij).trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) Q.pos.le).trans Q.slack))
  rw [unscale (by linarith [hi'.2.1]) (by linarith [hj'.2.1])] at h2
  have hp := pair_unit (Q.local_dist h ht hi) (Q.local_dist h ht hj) (D i j)
  linarith only [h2,mul_le_mul_of_nonneg_right h1 hp.1,mul_le_mul_of_nonneg_left hp.2 hu.le]

end Setup

/-- The remaining rows use their old names in the reservoir,
even when two injections have overlapping images. -/
def restrict (D : I → I → V → V → Prop) (S : Finset I) (e : S → Fin L ↪ V)
    (i j : S) (x y : Fin L) := D i j (e i x) (e j y)

omit [Fintype I] [Fintype V] in
lemma restrict_ambient (ha : Admissible g D) (e : S → Fin L ↪ V) :
    Ambient g (restrict D S e) := by
  refine ⟨fun _ _ _ _ => ha.1 _ _ _ _,?_⟩
  intro i j hij
  obtain ⟨a,b,s,hs⟩ := ha.2 i j (fun h => hij (Subtype.ext h))
  exact ⟨(e i).trans a.toEmbedding,(e j).trans b.toEmbedding,s,fun _ _ => hs _ _⟩

lemma bits_fin (r : ℕ) : bits (Fintype.card (Fin (2^r))) = (r:ℝ) := by
  rw [bits,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have hx : 0 < log 2 := log_pos (by norm_num)
  field_simp

lemma cheap (e : S → Fin (2^r) ↪ V) (hu : 0 < u)
    (hcost : ∀ T ⊆ S, expense (weight D) T ≤ 2*c*(M - (erased S:ℝ)) * T.card)
    (he : ∀ i j, i ≠ j →
      density (restrict D S e i j) ≤ density (D i j) + 5*u)
    (hslack : 2*c*(M-(erased S:ℝ)) + Fintype.card I * (5*u) ≤ 2*c*r) :
    Induced (restrict D S e) c := by
  intro T
  rw [bits_fin]
  let f : S ↪ I := Function.Embedding.subtype _
  have ht : T.map f ⊆ S := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact j.property
  have hc := hcost (T.map f) ht
  rw [expense,card_map] at hc
  simp only [sum_map] at hc
  have h1 (i j : S) : weight (restrict D S e) i j ≤ weight D i j + 5*u := by
    by_cases h : i = j
    · subst j; simp [weight,hu.le]
    · have h' : i.val ≠ j.val := fun hx => h (Subtype.ext hx)
      simpa only [weight,ite_eq_right h,ite_eq_right h'] using he i j h
  apply (sum_le_sum (s := T) fun i _ => sum_le_sum (s := T) fun j _ => h1 i j).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hT : T.card ≤ Fintype.card I := by
    simpa using (T.map f).card_le_univ
  have hx := mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ Fintype.card I by exact_mod_cast hT)
    (by positivity : 0 ≤ 5*u)
  have hy := mul_le_mul_of_nonneg_right (le_trans (add_le_add le_rfl hx) hslack)
    (Nat.cast_nonneg T.card)
  change (∑ i ∈ T, ∑ j ∈ T, weight D i j) ≤ _ at hc
  linarith only [hc,hy]

lemma Setup.close (Q : Setup D K r t ρ δ u)
    (round : RoundGoal) (ha : Admissible g D) (sg : scaleGood g m r c)
    (ht : erased S ≤ t) (hu : 0 < u) (hk : Fintype.card I ≤ 3*m)
    (hL : (Fintype.card I:ℝ) ≤ (2:ℝ)^r*u^2)
    (hcost : ∀ T ⊆ S, expense (weight D) T ≤ 2*c*(M - (erased S:ℝ)) * T.card)
    (hslack : 2*c*(M-(erased S:ℝ)) + Fintype.card I * (5*u) ≤ 2*c*r) :
    ∃ x, Solution D x := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt Q.cards)
  let v := Classical.arbitrary V
  obtain ⟨w,h⟩ := Q.prepare ht
  by_cases hS : Nonempty S
  swap
  · apply h.complete (fun _ => v)
    exact ⟨fun i hi => (hS ⟨⟨i,hi⟩⟩).elim, fun i hi => (hS ⟨⟨i,hi⟩⟩).elim⟩
  let D' := fun i j : S => D i j
  let p := fun i : S => normalize (w i)
  have hcard : Fintype.card S ≤ Fintype.card I := by simpa using S.card_le_univ
  have hh : (Fintype.card S:ℝ) ≤ ((2^r:ℕ):ℝ)*u^2 := by
    push_cast
    exact (Nat.cast_le.mpr hcard).trans hL
  obtain ⟨e,he,hp⟩ := round D' p (by exact Nat.one_le_two_pow) hu hh
    (fun _ _ _ _ => Q.sym _ _ _ _) (fun i => Q.dist h ht i.property
      (by positivity : 0 < 2^r) le_rfl)
  have hd : Induced (restrict D S e) c := by
    apply cheap e hu hcost _ hslack
    intro i j hij
    have h' := Q.pair_later h ht hu i.property j.property (fun hx => hij (Subtype.ext hx))
    apply (hp i j hij).trans
    exact (add_le_add h' le_rfl).trans (by linarith)
  obtain ⟨x,hx⟩ := sg.2 S (hcard.trans hk) _ (restrict_ambient ha e) hd
  let y := fun i => if hi : i ∈ S then e ⟨i,hi⟩ (x ⟨i,hi⟩) else v
  apply h.complete y
  constructor
  · intro i hi
    have hm := (Q.amount h ht hi).2.1
    have hy := he ⟨i,hi⟩ (x ⟨i,hi⟩)
    rw [show y i = _ from dite_eq_left hi]
    exact (div_pos_iff_of_pos_right (by linarith : 0 < mass (w i))).mp hy
  intro i hi j hj hij
  rw [show y i = _ from dite_eq_left hi,show y j = _ from dite_eq_left hj]
  exact hx ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hij (congrArg Subtype.val he))

end Trim
end Ramsey.Transversal
