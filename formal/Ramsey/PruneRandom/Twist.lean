module
public import Ramsey.PruneRandom.Bound
public import Ramsey.Signed.Reroll

/-! # Averaging out the unmatched positions before rerolling the matching -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.PruneRandom
open Signed Prune
open Guards (mark mark_of mark_not mark_nonneg mark_mono mark_union avg_product)

variable {r n t : ℕ} {P F M : Finset (Edge r)}

/-- The test is arbitrary and need not be a product over positions. -/
def coeff (ω : Bits r n) (P F M : Finset (Edge r)) (f : Side r n → ℝ)
    (X : Side r n) :=
  𝔼 Y, f (patch (center M) X Y) * blend ω P F (patch (center M) X Y)

theorem coeff_bound [NeZero n] (hr : r ≤ 2^t) (ht : 8 ≤ t) (h : Legal t P F M)
    {f : Side r n → ℝ} (hf : ∀ X, |f X| ≤ 1)
    {ω : Bits r n} (hw : Regular ω t) (X : Side r n) :
    |coeff ω P F M f X| ≤ 2^(8*t*M.card) := by
  have hb (Z : Side r n) : |f Z * blend ω P F Z| ≤ mass ω F Z := by
    change |f Z * ((∏ e ∈ P, rowSign ω e Z) * mass ω F Z)| ≤ _
    rw [abs_mul,abs_mul,abs_of_nonneg (mass_nonneg ω F Z),abs_prod]
    simp only [rowSign,abs_spin,prod_const_one,one_mul]
    exact mul_le_of_le_one_left (mass_nonneg _ _ _) (hf _)
  exact (abs_avg_le _).trans <| (expect_le_expect fun _ _ => hb _).trans
    (mass_bound hr ht h hw X)

def address (M : Finset (Edge r)) (n : ℕ) (e : M) (X : Side r n) := valPair e X

theorem tensor_patch (θ : M → Pair n → Bool) (X Y : Side r n) :
    tensor (address M n) θ (patch (center M) X Y) = tensor (address M n) θ X := by
  apply prod_congr rfl
  intro e _
  have hl : e.val.1 ∈ center M := mem_center.mpr ⟨_,e.2,.inl rfl⟩
  have hr : e.val.2 ∈ center M := mem_center.mpr ⟨_,e.2,.inr rfl⟩
  simp [address,valPair,patch,hl,hr]

theorem twist_forced (hp : M ⊆ P) (ω : Bits r n) (θ : M → Pair n → Bool)
    (Z : Side r n) :
    (∏ e ∈ P, rowSign (reroll M θ ω) e Z) =
      (∏ e ∈ P, rowSign ω e Z) * tensor (address M n) θ Z := by
  have he : (∏ e ∈ P \ M, rowSign (reroll M θ ω) e Z) =
      ∏ e ∈ P \ M, rowSign ω e Z :=
    prod_congr rfl fun _ e => reroll_out _ _ _ _ (mem_sdiff.mp e).2 _
  rw [← prod_sdiff (f := fun e => rowSign (reroll M θ ω) e Z) hp,
      ← prod_sdiff (f := fun e => rowSign ω e Z) hp,he,mul_assoc]
  congr 1
  rw [prod_subtype M (p := fun e => e ∈ M) (fun _ => Iff.rfl),
    prod_subtype M (p := fun e => e ∈ M) (fun _ => Iff.rfl)]
  simp_rw [reroll_in,prod_mul_distrib]
  rfl

theorem twist_blend (h : Legal t P F M) (ω : Bits r n) (θ : M → Pair n → Bool)
    (Z : Side r n) :
    blend (reroll M θ ω) P F Z = blend ω P F Z * tensor (address M n) θ Z := by
  have he : (∏ e ∈ F, (1 + rowSign (reroll M θ ω) e Z)) =
      ∏ e ∈ F, (1 + rowSign ω e Z) := by
    refine prod_congr rfl fun e he => ?_
    have hn : e ∉ M := fun hm => disjoint_left.mp h.disj (h.sub hm) he
    rw [reroll_out _ _ _ _ hn]
  rw [blend,blend,he,twist_forced h.sub,mul_right_comm]

theorem twist_coeff (h : Legal t P F M) (ω : Bits r n) (θ : M → Pair n → Bool)
    (f : Side r n → ℝ) (X : Side r n) :
    coeff (reroll M θ ω) P F M f X = coeff ω P F M f X * tensor (address M n) θ X := by
  unfold coeff
  rw [expect_mul]
  exact expect_congr rfl fun Y _ => by rw [twist_blend h,tensor_patch,mul_assoc]

theorem twist_abs (h : Legal t P F M) (ω : Bits r n) (θ : M → Pair n → Bool)
    (f : Side r n → ℝ) (X : Side r n) :
    |coeff (reroll M θ ω) P F M f X| = |coeff ω P F M f X| := by
  rw [twist_coeff h,abs_mul,tensor,abs_prod]
  simp

theorem twist_average [NeZero n] (h : Legal t P F M) (ω : Bits r n)
    (θ : M → Pair n → Bool) (f : Side r n → ℝ) :
    (𝔼 X, f X * blend (reroll M θ ω) P F X) =
      𝔼 X, coeff ω P F M f X * tensor (address M n) θ X := by
  rw [avg_patch (center M)]
  exact expect_congr rfl fun _ _ => twist_coeff h _ _ _ _

end Ramsey.PruneRandom
