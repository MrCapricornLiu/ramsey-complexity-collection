module
public import Ramsey.Shift.Challenge

/-! # A family of matchings with triangular interference -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Shift

structure Shifts (J A V : Type) where
  loc : J → A → V
  unique : ∀ j, Injective (loc j)
  price : A → J → ℤ
  earlier : ∀ j a k c, j ≠ k → loc j a = loc k c → price a k < price a j

abbrev Grid (q : ℕ) := Fin q × Fin (q^2)
abbrev Output (q : ℕ) := Fin (2*q) × Fin (2*q^2)

variable {q : ℕ} {J : Type}

def slot (u : Grid q) (a : Fin q) : Output q :=
  (⟨u.1.val+a.val,by omega⟩,⟨u.2.val+a.val^2,by
    have := Nat.pow_lt_pow_left a.isLt (by decide : 2 ≠ 0)
    omega⟩)

def potential (a : Fin q) (u : Grid q) : ℤ :=
  u.2.val - 2 * (a.val:ℤ) * u.1.val

theorem drops {u v : Grid q} {a b : Fin q} (h : u ≠ v)
    (e : slot u a = slot v b) : potential a v < potential a u := by
  have e₁ : u.1.val + a.val = v.1.val + b.val :=
    congrArg (fun t : Output q => t.1.val) e
  have e₂ : u.2.val + a.val^2 = v.2.val + b.val^2 :=
    congrArg (fun t : Output q => t.2.val) e
  have hab : a.val ≠ b.val := by
    intro ha
    rw [ha] at e₁ e₂
    exact h (Prod.ext (Fin.ext (Nat.add_right_cancel e₁)) (Fin.ext (Nat.add_right_cancel e₂)))
  have ep : (u.1.val:ℤ)+a.val = v.1.val+b.val := by exact_mod_cast e₁
  have eq : (u.2.val:ℤ)+(a.val:ℤ)^2 = v.2.val+(b.val:ℤ)^2 := by exact_mod_cast e₂
  have hs : (0:ℤ) < (a.val - (b.val:ℤ))^2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab))
  unfold potential
  nlinarith only [hs,eq,congrArg (fun t : ℤ => 2*(a.val:ℤ)*t) ep]

def parabola (e : J ↪ Grid q) : Shifts J (Fin q) (Output q) where
  loc j := slot (e j)
  price a j := potential a (e j)
  unique j := by
    intro a b he
    have h : (e j).1.val + a.val = (e j).1.val + b.val :=
      congrArg (fun t : Output q => t.1.val) he
    exact Fin.ext (Nat.add_left_cancel h)
  earlier _ _ _ _ h := drops (e.injective.ne h)

end Ramsey.Shift
