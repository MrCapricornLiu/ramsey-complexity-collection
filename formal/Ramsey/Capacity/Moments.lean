module
public import Ramsey.Capacity.Atoms

/-! # Integer second moments for light correlated labels -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

namespace Moments
variable {α β Ω : Type} [Fintype Ω] [DecidableEq α] {H : ℕ}

def flip (a : α) (ω : α → Bool) (x : α) : Bool := if x = a then !(ω x) else ω x

def sgn (z : Bool) : ℤ := if z then 1 else -1

def sign (a : α) (ω : α → Bool) : ℤ := sgn (ω a)

def bond (a b : α) (ω : α → Bool) : ℤ :=
  if a = b then 0 else sign a ω * sign b ω

theorem odd [Fintype α] (a : α) (f : (α → Bool) → ℤ) (hf : ∀ ω, f (flip a ω) = -f ω) :
    ∑ ω, f ω = 0 := by
  apply sum_involution (fun ω _ => flip a ω)
  · intro ω _
    rw [hf,add_neg_cancel]
  · intro ω _ _ h
    have := congrFun h a
    cases hg : ω a <;> simp [flip,hg] at this
  · exact fun _ _ => mem_univ _
  · intro ω _
    funext x
    by_cases h : x = a <;> simp [flip,h]

theorem negate (a : α) (ω : α → Bool) : sign a (flip a ω) = -sign a ω := by
  cases h : ω a <;> simp [sign,flip,sgn,h]

theorem unchanged {a b : α} (h : b ≠ a) (ω : α → Bool) :
    sign b (flip a ω) = sign b ω := by simp [sign,flip,h]

omit [DecidableEq α] in
theorem abs_sign (a : α) (ω : α → Bool) : |sign a ω| = 1 := by
  cases h : ω a <;> simp [sign,sgn,h]

theorem abs_bond (a b : α) (ω : α → Bool) : |bond a b ω| ≤ 1 := by
  unfold bond
  split <;> simp [abs_mul,abs_sign]

/-- A row has at most H potentially nonzero correlations. -/
theorem moment (T : Finset β) (f : β → Ω → ℤ) (R : β → β → Prop)
    [DecidableRel R]
    (thin : ∀ i, (T.filter (R i)).card ≤ H)
    (size : ∀ i ω, |f i ω| ≤ 1)
    (orth : ∀ i j, ¬ R i j → ∑ ω, f i ω * f j ω = 0) :
    ∑ ω, (∑ i ∈ T, f i ω)^2 ≤ (T.card:ℤ) * H * Fintype.card Ω := by
  have row (i : β) :
      ∑ j ∈ T, ∑ ω, f i ω * f j ω ≤ (H:ℤ) * Fintype.card Ω := by
    calc
      _ ≤ ∑ j ∈ T, if R i j then (Fintype.card Ω:ℤ) else 0 := by
        apply sum_le_sum
        intro j _
        split
        next =>
          calc
            _ ≤ ∑ _ω : Ω, (1:ℤ) := by
              apply sum_le_sum
              intro ω _
              apply (le_abs_self _).trans
              rw [abs_mul]
              exact (mul_le_mul (size i ω) (size j ω) (abs_nonneg _) zero_le_one).trans
                (by simp)
            _ = _ := by simp
        next h => exact (orth _ _ h).le
      _ = ((T.filter (R i)).card:ℤ) * Fintype.card Ω := by rw [← sum_filter]; simp
      _ ≤ _ := by gcongr; exact thin _
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, ∑ ω, f i ω * f j ω := by
      simp_rw [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _i ∈ T, (H:ℤ) * Fintype.card Ω := sum_le_sum fun i _ => row i
    _ = _ := by simp [mul_assoc]

theorem sign_moment [Fintype α] (T : Finset β) (u : β → α) (hu : Thin T u H) :
    ∑ ω, (∑ i ∈ T, sign (u i) ω)^2 ≤ (T.card:ℤ) * H * Fintype.card (α → Bool) := by
  apply moment T (fun i => sign (u i)) (fun i j => u j = u i)
    (fun i => hu (u i)) (fun _ _ => (abs_sign _ _).le)
  intro i j h
  apply odd (u i)
  intro ω
  rw [negate,unchanged h,neg_mul]

theorem bond_moment [Fintype α] (T : Finset β) (u v : β → α) (hu : Thin T u H) (hv : Thin T v H) :
    ∑ ω, (∑ i ∈ T, bond (u i) (v i) ω)^2 ≤
      (T.card:ℤ) * ↑(2*H : ℕ) * Fintype.card (α → Bool) := by
  apply moment T (fun i => bond (u i) (v i)) (fun i j => u j = u i ∨ v j = u i)
    _ (fun _ _ => abs_bond _ _ _)
  · intro i j h
    push Not at h
    by_cases he : u i = v i
    · simp [bond,he]
    apply odd (u i)
    intro ω
    by_cases h' : u j = v j <;>
      simp [bond,he,h',negate,unchanged (Ne.symm he),unchanged h.1,unchanged h.2]
  intro i
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have := hu (u i)
  have := hv (u i)
  omega

end Moments

end Ramsey.Capacity
