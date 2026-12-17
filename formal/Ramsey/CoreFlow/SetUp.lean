module
public import Ramsey.CoreFlow.DrawGoal

/-! # The unnormalized update, cutoff and forward exponential potential -/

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

def raw (W : Table I V) (p : I → V → ℝ) (i : I) (y : V) (j : I) (v : V) :=
  p j v * W j i v y

def addMark (B : Table I V) (b : I → V → ℝ) (i : I) (y : V) (j : I) (v : V) :=
  b j v + B i j y v

def keep (L : ℝ) (p b : I → V → ℝ) (j : I) (v : V) :=
  if b j v ≤ L then p j v else 0

variable [Fintype V]

def forecast (W B : Table I V) (p : I → V → ℝ) (U : Finset I) (j : I) (v : V) :=
  ∑ h ∈ U, ∑ u, p h u * mark W B h j u v

def expo (W B : Table I V) (p b : I → V → ℝ) (π : I → ℕ)
    (S : Finset I) (θ L : ℝ) (j : I) (v : V) :=
  θ * (b j v - L) + tilt θ * forecast W B p (before π S j) j v

def credit (W B : Table I V) (p b : I → V → ℝ) (π : I → ℕ)
    (S : Finset I) (θ L : ℝ) (j : I) (v : V) :=
  p j v * exp (expo W B p b π S θ L j v)

def pot (W B : Table I V) (p b : I → V → ℝ) (π : I → ℕ)
    (S : Finset I) (θ L : ℝ) :=
  ∑ j ∈ S, ∑ v, credit W B p b π S θ L j v

def total (L : ℝ) (p b : I → V → ℝ) (j : I) :=
  ∑ v, keep L p b j v

def trim (L : ℝ) (p b : I → V → ℝ) (j : I) (v : V) :=
  keep L p b j v / total L p b j

def clean (W B : Table I V) (p b : I → V → ℝ) (S : Finset I)
    (i : I) (L τ : ℝ) : Finset V :=
  univ.filter fun y => ∀ j ∈ S.erase i, 1-τ ≤ total L (raw W p i y) (addMark B b i y) j

structure Safe (p b : I → V → ℝ) (H L k : ℝ) (S : Finset I) : Prop where
  prob : ∀ j ∈ S, Dist (p j) k
  small : ∀ j ∈ S, ∀ v, p j v ≤ H * (2:ℝ)^(b j v)
  stop : ∀ j ∈ S, ∀ v, p j v ≠ 0 → b j v ≤ L

omit [Fintype V] in
theorem Integral.bounds (h : Integral W B) (i j : I) (u v : V) :
    0 ≤ B i j u v ∧ B i j u v ≤ 1 ∧ 0 ≤ mark W B i j u v ∧ mark W B i j u v ≤ 2 := by
  unfold mark
  rcases h.cell i j u v with a|a|a <;> simp [a.1,a.2]

omit [Fintype V] in
theorem Integral.moment (h : Integral W B) (i j : I) (u v : V) (θ : ℝ) :
    W j i v u * exp (θ * B i j u v) = W i j u v + tilt θ * mark W B i j u v := by
  rw [h.wt.symm,mark,tilt]
  rcases h.cell i j u v with a|a|a <;> simp [a.1,a.2]
  ring

omit [Fintype V] in
theorem Integral.power (h : Integral W B) (i j : I) (u v : V) (h' : W i j u v ≠ 0) :
    W i j u v = (2:ℝ)^B i j u v := by
  rcases h.cell i j u v with a|a|a
  · exact (h' a.1).elim
  · simp [a.1,a.2]
  simp [a.1,a.2]

theorem tilt_nonneg (hθ : 0 ≤ θ) : 0 ≤ tilt θ :=
  sub_nonneg.mpr (Real.one_le_exp hθ)

theorem factor_ge (hτ : 0 ≤ τ) : 1 ≤ factor τ := by unfold factor; linarith

end Ramsey.CoreFlow
