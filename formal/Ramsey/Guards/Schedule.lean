module
public import Ramsey.Guards.Moment

/-! # Packing disjoint grids in the required vertex set -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

section
def width (h : ℕ) : ℕ := 2^(11*h/16)
def rounds (h : ℕ) : ℕ := h*h

theorem width_pos (h : ℕ) : 0 < width h := by unfold width; positivity

theorem eventual_room : ∀ᶠ h : ℕ in atTop, 64 ≤ h ∧ h^3 ≤ 2^(h/16) := by
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt 3
    (show (1:ℝ) < 2 by norm_num)).eventually_lt_const
    (show (0:ℝ) < 1 / 32^3 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  filter_upwards [eventually_ge_atTop (16*N+64)] with h hh
  refine ⟨by omega, (Nat.pow_le_pow_left (show h ≤ 32*(h/16) by omega) 3).trans ?_⟩
  have he := hN (h/16) (by omega)
  change ((↑(h/16) : ℝ)^3 / 2^(h/16)) < 1 / 32^3 at he
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, ← mul_pow] at he
  exact_mod_cast he.le

theorem width_bound {h q : ℕ} (hh : 64 ≤ h) (hc : h^3 ≤ 2^(h/16)) (hq : q ≤ h/8) :
    2*h*overlapWeight h q ≤ width h := by
  have h₀ : 4*h ≤ h^3 := by
    have hb : 4 ≤ h^2 := by nlinarith
    exact (Nat.mul_le_mul_right h hb).trans_eq (pow_succ h 2).symm
  have hl : 2*h*2^(h/2 + q + 1) ≤ width h := by
    calc
      _ = (4*h)*2^(h/2+q) := by rw [pow_succ]; ring
      _ ≤ 2^(h/16)*2^(h/2+q) := Nat.mul_le_mul_right _ (h₀.trans hc)
      _ ≤ width h := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (show h/16 + (h/2+q) ≤ 11*h/16 by omega)
  unfold overlapWeight
  exact_mod_cast hl

theorem room_bound {h : ℕ} (hc : h^3 ≤ 2^(h/16)) :
    rounds h * (h * width h) ≤ 2^(3*h/4) := by
  calc
    _ = h^3 * width h := by unfold rounds; ring
    _ ≤ 2^(h/16) * width h := Nat.mul_le_mul_right _ hc
    _ ≤ _ := by
      unfold width
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem batch_bound {h q : ℕ} (hh : 64 ≤ h) (hq : q ≤ h/8) :
    (2:ℝ)^(h*q) * (1/2)^rounds h ≤ 1/4 := by
  have hl : h*q + 2 ≤ rounds h := by
    unfold rounds
    nlinarith [Nat.mul_le_mul_left h (show q+1 ≤ h by omega)]
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by norm_num), one_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hl

end

section
abbrev Pack (h : ℕ) := Fin (rounds h) × Grid h (width h)

variable {h q : ℕ}

def slot (hc : h^3 ≤ 2^(h/16)) : Pack h ↪ Space h :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv).toEmbedding.trans (Fin.castLEEmb (room_bound hc))

theorem slot_lt (hc : h^3 ≤ 2^(h/16)) (b : Fin (rounds h)) {i j : Fin h}
    (hij : i < j) (a d : Fin (width h)) :
    slot hc (b,i,a) < slot hc (b,j,d) := by
  change (finProdFinEquiv (b,finProdFinEquiv (i,a))).val <
    (finProdFinEquiv (b,finProdFinEquiv (j,d))).val
  simp only [finProdFinEquiv_apply_val]
  have ht : width h * (i.val + 1) ≤ width h * j.val := Nat.mul_le_mul_left _ hij
  rw [Nat.mul_succ] at ht
  omega

def block (hc : h^3 ≤ 2^(h/16)) (x : Space h → Cell h q)
    (b : Fin (rounds h)) (t : Grid h (width h)) : Cell h q :=
  x (slot hc (b,t))

def label (A : Fin q → Addr h) (u : Addr h) : Addr q := fun j => dotProduct (A j) u

end


end Ramsey.Guards
