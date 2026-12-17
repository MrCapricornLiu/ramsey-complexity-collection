module
public import Ramsey.Signed.Contract

/-! # Conditioning on all but the matching bits -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n : ℕ}

def probes (M : Finset (Edge r)) (n : ℕ) : M × Pair n ↪ BitKey r n where
  toFun p := xkey p.1.val p.2
  inj' := by
    rintro ⟨e,a⟩ ⟨f,b⟩ eq
    obtain ⟨he,hp⟩ := xkey_eq.mp eq
    exact Prod.ext (Subtype.ext he) hp

def reroll (M : Finset (Edge r)) (θ : M → Pair n → Bool) (ω : Bits r n) : Bits r n :=
  fun z => ω z ^^ Function.extend (probes M n) (uncurry θ) (fun _ => false) z

theorem reroll_avg (M : Finset (Edge r)) (f : Bits r n → ℝ) :
    (𝔼 ω, f ω) = 𝔼 ω, 𝔼 θ, f (reroll M θ ω) := by
  have he (θ : M → Pair n → Bool) : Involutive (reroll M θ) := by
    intro ω
    funext k
    simp [reroll]
  rw [expect_comm]
  have hθ (θ : M → Pair n → Bool) : (𝔼 ω, f (reroll M θ ω)) = 𝔼 ω, f ω :=
    Fintype.expect_equiv (he θ).toPerm _ _ fun _ => rfl
  simp_rw [hθ, Fintype.expect_const]

theorem reroll_in (M : Finset (Edge r)) (θ : M → Pair n → Bool) (ω : Bits r n)
    (e : M) (X : Side r n) :
    rowSign (reroll M θ ω) e X =
      rowSign ω e X * phase (θ e (valPair e X)) := by
  have he := (probes M n).injective.extend_apply (uncurry θ) (fun _ => false)
    (e,valPair e X)
  change Function.extend (probes M n) (uncurry θ) (fun _ => false)
    (xkey e (valPair e X)) = θ e (valPair e X) at he
  rw [rowSign,reroll,he,spin_xor]
  rfl

theorem reroll_out (M : Finset (Edge r)) (θ : M → Pair n → Bool) (ω : Bits r n)
    (e : Edge r) (he : e ∉ M) (X : Side r n) :
    rowSign (reroll M θ ω) e X = rowSign ω e X := by
  have hn : ¬∃ p, probes M n p = xkey e (valPair e X) := by
    rintro ⟨p,hp⟩
    exact he ((xkey_eq.mp hp).1 ▸ p.1.property)
  simp only [rowSign,reroll,Function.extend_apply' _ _ _ hn,Bool.xor_false]

theorem rho_fixed (M F : Finset (Edge r)) (θ : M → Pair n → Bool) (ω : Bits r n)
    (i : Fin r) (hi : i ∉ center M) (X : Side r n) (x : Fin n) :
    rho (reroll M θ ω) F i X x = rho ω F i X x := by
  refine prod_congr rfl fun e _ => ?_
  by_cases he : Touch i e
  · have hn : e ∉ M := fun hm => hi (mem_center.mpr ⟨_,hm,he⟩)
    rw [ite_eq_left he, ite_eq_left he, reroll_out _ _ _ _ hn]
  · rw [ite_eq_right he, ite_eq_right he]

theorem residual_fixed (M F : Finset (Edge r)) (θ : M → Pair n → Bool) (ω : Bits r n)
    (u : Unary r n) (X : Side r n) :
    residual (reroll M θ ω) F M u X = residual ω F M u X := by
  unfold residual
  congr 1
  · exact prod_congr rfl fun e he => reroll_out M θ ω e (mem_sdiff.mp he).2 _
  · refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ center M
    · rw [ite_eq_left hi,ite_eq_left hi]
    · rw [ite_eq_right hi,ite_eq_right hi]
      exact expect_congr rfl fun x _ => by rw [rho_fixed _ _ _ _ _ hi]

end

section
variable {r n : ℕ} [NeZero n] {M F : Finset (Edge r)}

def peak (ω : Bits r n) (F M : Finset (Edge r)) (u : Unary r n) : ℝ :=
  univ.sup' univ_nonempty fun X => |residual ω F M u X|

def Suppressed (ω : Bits r n) (F M : Finset (Edge r)) (u : Unary r n) (δ : ℝ) : Prop :=
  |cost ω F u| ≤ peak ω F M u * δ^M.card

theorem residual_le (ω : Bits r n) (F M : Finset (Edge r)) (u : Unary r n)
    (X : Side r n) : |residual ω F M u X| ≤ peak ω F M u :=
  le_sup' (fun Y => |residual ω F M u Y|) (mem_univ X)

theorem peak_le (ω : Bits r n) (F M : Finset (Edge r)) (u : Unary r n) {a : ℝ}
    (h : ∀ X, |residual ω F M u X| ≤ a) : peak ω F M u ≤ a :=
  sup'_le _ _ fun X _ => h X

def fixedWeight (ω : Bits r n) (M F : Finset (Edge r)) (u : Unary r n)
    (X : Side r n) : ℝ := residual ω F M u X * ∏ e ∈ M, rowSign ω e X

theorem fixed_le (ω : Bits r n) (M F : Finset (Edge r)) (u : Unary r n)
    (X : Side r n) : |fixedWeight ω M F u X| ≤ peak ω F M u := by
  rw [fixedWeight,abs_mul,abs_prod]
  simpa [rowSign] using residual_le ω F M u X

theorem reroll_cost (hm : Covering M F) (ω : Bits r n) (θ : M → Pair n → Bool)
    (u : Unary r n) :
    cost (reroll M θ ω) F u =
      𝔼 X, fixedWeight ω M F u X * tensor (fun e : M => valPair e.val) θ X := by
  rw [contract _ _ hm]
  refine expect_congr rfl fun X _ => ?_
  rw [residual_fixed, fixedWeight, prod_subtype M (p := fun e => e ∈ M) (fun _ => Iff.rfl),
    prod_subtype M (p := fun e => e ∈ M) (fun _ => Iff.rfl)]
  simp_rw [reroll_in, prod_mul_distrib]
  rw [mul_assoc]
  rfl

theorem suppress_tail (hm : Covering M F) (hs : F ⊆ edges r) (u : Unary r n)
    (m : ℕ) {δ z : ℝ} (hd : 0 < δ) (hz : 0 ≤ z)
    (hn : 4*m / (n:ℝ)^2 ≤ δ^2*z) :
    (𝔼 ω, mark (¬ Suppressed ω F M u δ)) ≤ (z^m)^M.card := by
  rw [reroll_avg M]
  refine expect_le univ_nonempty fun ω _ => ?_
  have hb : 0 ≤ peak ω F M u := by
    exact (abs_nonneg _).trans (fixed_le ω M F u (fun _ => ⟨0,NeZero.pos _⟩))
  have he (θ : M → Pair n → Bool) :
      peak (reroll M θ ω) F M u = peak ω F M u := by
    unfold peak
    simp_rw [residual_fixed]
  have hn' : 4*m / (Fintype.card (Pair n):ℝ) ≤ δ^2*z := by
    simpa [Pair,Fintype.card_prod,pow_two] using hn
  have ht := tensor_tail (packing_keys M hm.pack (hm.sub.trans hs))
    _ hb (fixed_le ω M F u) m hd hz hn'
  rw [Fintype.card_coe] at ht
  simp only [Suppressed,not_le,he,reroll_cost hm]
  exact ht

end


end Ramsey.Signed
