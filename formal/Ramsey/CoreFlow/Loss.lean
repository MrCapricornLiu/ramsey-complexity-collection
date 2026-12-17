module
public import Ramsey.CoreFlow.Support

/-! # Accumulation of the rejected mass along all draw sequences -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix
open Real (exp)

variable {I V : Type}
  {W B : Table I V} {k A η D θ τ L M H : ℝ} {x z : I → V} {p b : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I} {π : I → ℕ} {i j l : I}

variable [Fintype V]

def debt (a : ℕ) (R C X : ℝ) := a * R^a * (X + a*C)

def due (a : ℕ) (R C X : ℝ) := X + (a:ℝ) * R^(a+1) * (X + a*C)

variable {a : ℕ} {R C X Y : ℝ}

theorem charge_ok (hR : 1 ≤ R) (hc : 0 ≤ C) (hx : 0 ≤ X) (hy : Y ≤ R * X) :
    debt a R C Y ≤ due a R C X := by
  have hr := zero_le_one.trans hR
  apply le_add_of_nonneg_of_le hx
  rw [debt,pow_succ,← mul_assoc,mul_assoc _ R]
  have he := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg a) hc) hR
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem charge_bad (hR : 1 ≤ R) (hc : 0 ≤ C) (hx : 0 ≤ X) (hy : τ ≤ X) :
    τ ≤ due a R C X := by
  have hr := zero_le_one.trans hR
  exact hy.trans (le_add_of_nonneg_right (by positivity))

theorem step_mean (hR : 1 ≤ R) (hc : 0 ≤ C) (hx : 0 ≤ X)
    {q f : V → ℝ} (hp : Dist q k) (h : (∑ y, q y * f y) ≤ X + C) :
    (∑ y, q y * due a R C (f y)) ≤ debt (a+1) R C X := by
  have hr := zero_le_one.trans hR
  have h1 := le_mul_of_one_le_left (add_nonneg hx hc) (one_le_pow₀ hR (n:=a+1))
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a * R^(a+1))
  simp only [due,mul_add,sum_add_distrib,mul_left_comm (q _) ((a:ℝ)*R^(a+1)),
    ← sum_mul,hp.mass,one_mul,← mul_sum]
  rw [debt,Nat.cast_add,Nat.cast_one]
  linarith only [h,h1,h2,mul_nonneg (by positivity : 0 ≤ R^(a+1)) (mul_nonneg
    (Nat.cast_nonneg a) hc)]

theorem accumulate [Fintype I] (hR : 1 ≤ R) (hc : 0 ≤ C) (hx : 0 ≤ X)
    {q f : V → ℝ} (hp : Dist q k) (h : (∑ y, q y * f y) ≤ X + C)
    {s : Finset V} {g : V → (I → V) → ℝ}
    (hs : ∀ y ∈ s, τ * (1 - ∑ z, g y z) ≤ due a R C (f y))
    (hn : ∀ y ∉ s, τ ≤ due a R C (f y)) :
    τ * (1 - ∑ z, mix q s g z) ≤ debt (a+1) R C X := by
  rw [sum_mix]
  have he : s = univ.filter (fun y => y ∈ s) := by ext; simp
  conv_lhs => rw [he,sum_filter]
  apply le_trans _ (step_mean hR hc hx hp h)
  conv_lhs => rw [← hp.mass,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro y _
  split
  · next hy => linarith only [mul_le_mul_of_nonneg_left (hs y hy) (hp.nonneg y)]
  next hy => linarith only [mul_le_mul_of_nonneg_left (hn y hy) (hp.nonneg y)]

end Ramsey.CoreFlow
