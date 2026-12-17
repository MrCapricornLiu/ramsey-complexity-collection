module
public import Ramsey.Simultaneous

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

def editT (b : ℕ) := b^2/2048
def editZ (m b : ℕ) := (editT b : ℝ)/(8*(3*(m:ℝ)^2+1))

theorem edit_params {m b : ℕ} (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 8192*m ≤ b^2) :
    2*m+1 ≤ editT b ∧ 3*editT b+2 < threshold b ∧
    0 < editZ m b ∧ editZ m b ≤ 1/4 ∧
    8*editZ m b*(Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ editT b := by
  have ht : 2*m+1 ≤ editT b := by unfold editT; omega
  have hp : 0 < editT b := by omega
  have he : Fintype.card (Var (Positions m) (Fin m)) = 3*m*m+1 := by
    simp [Var, Positions]
  have hm' : (editT b : ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_left (by omega : b ≤ m) 2)
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · have hx : b ≤ 16*(b/8) := by omega
    have hy : b ≤ 32*(b/32+1) := by omega
    have hbound : b^2 ≤ 512 * threshold b := by
      unfold threshold
      nlinarith only [Nat.mul_le_mul hx hy]
    unfold editT
    omega
  · unfold editZ
    positivity
  · unfold editZ
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [sq_nonneg (m:ℝ)]
  · rw [he]
    push_cast
    unfold editZ
    apply le_of_eq
    field_simp

theorem edit_exp (m b : ℕ) :
    editZ m b * editT b / 2 = (editT b : ℝ)^2 / (16 * (3*(m:ℝ)^2+1)) := by
  unfold editZ
  field_simp
  ring

end Ramsey.Parity
