module
public import Ramsey.Capacity.Goal

/-! # Conditioning and multiplication for the original PC rules -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {σ F : Type} [Field F]
variable {A B : Set (MvPolynomial σ F)} {D E : ℕ} {p q : MvPolynomial σ F}

theorem relax (hp : PC A D p) (hd : D ≤ E) : PC A E p := by
  induction hp with
  | input h d => exact .input h (d.trans hd)
  | boolean z d => exact .boolean z (d.trans hd)
  | linear c d _ _ a b => exact .linear c d a b
  | times z _ h a => exact .times z a (h.trans hd)

theorem refeed (hp : PC A D p) (hd : D ≤ E)
    (ha : ∀ x ∈ A, x.totalDegree ≤ D → PC B E x) : PC B E p := by
  induction hp with
  | input h d => exact ha _ h d
  | boolean z d => exact .boolean z (d.trans hd)
  | linear c d _ _ a b => exact .linear c d a b
  | times z _ h a => exact .times z a (h.trans hd)

theorem zero_of (hp : PC A D p) : PC A D 0 := by
  simpa using PC.linear 0 0 hp hp

theorem plus (hp : PC A D p) (hq : PC A D q) : PC A D (p + q) := by
  simpa using PC.linear 1 1 hp hq

theorem minus (hp : PC A D p) (hq : PC A D q) : PC A D (p - q) := by
  simpa [sub_eq_add_neg] using PC.linear 1 (-1) hp hq

theorem scaleLine (c : F) (hp : PC A D p) : PC A D (c • p) := by
  simpa using PC.linear c 0 hp hp

theorem lineSum {ι : Type} {S : Finset ι} {f : ι → MvPolynomial σ F}
    (hz : PC A D 0) (h : ∀ i ∈ S, PC A D (f i)) : PC A D (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using hz
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact plus (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

private theorem timesPow (z : σ) (n : ℕ) (hp : PC A D p)
    (hd : n + p.totalDegree ≤ D) : PC A D (X z ^ n * p) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    apply PC.times _ (ih (by omega))
    rw [← mul_assoc, ← pow_succ']
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow]; exact hd)

private theorem timesMono (e : σ →₀ ℕ) (a : F) (hp : PC A D p)
    (hd : e.sum (fun _ n => n) + p.totalDegree ≤ D) : PC A D (monomial e a * p) := by
  induction e using Finsupp.induction with
  | zero =>
    simpa only [monomial_zero', MvPolynomial.smul_eq_C_mul] using scaleLine a hp
  | single_add z n e _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at hd
    rw [monomial_single_add, mul_assoc]
    apply timesPow _ _ (ih (by omega))
    have h : (monomial e a).totalDegree ≤ e.sum (fun _ n => n) :=
      totalDegree_monomial_le _ _
    have := totalDegree_mul (monomial e a) p
    omega

theorem mulLine (hp : PC A D p) (q : MvPolynomial σ F)
    (hd : q.totalDegree + p.totalDegree ≤ D) : PC A D (q * p) := by
  conv_rhs => rw [q.as_sum, Finset.sum_mul]
  exact lineSum (zero_of hp) fun e he =>
    timesMono _ _ hp ((Nat.add_le_add_right (le_totalDegree he) _).trans hd)

theorem mulRight (hp : PC A D p) (q : MvPolynomial σ F)
    (hd : p.totalDegree + q.totalDegree ≤ D) : PC A D (p * q) := by
  rw [mul_comm]
  exact mulLine hp q (by omega)

/-- Keep an outer multiplier throughout the derivation, including at a
variable multiplication following cancellations in previous lines. -/
theorem liftLine (hp : PC A D p) (q : MvPolynomial σ F)
    (hd : q.totalDegree + D ≤ E)
    (ha : ∀ x ∈ A, x.totalDegree ≤ D → PC B E (q * x)) : PC B E (q * p) := by
  induction hp with
  | input h d => exact ha _ h d
  | boolean z d => exact mulLine (.boolean z (by omega)) q (by omega)
  | linear c d _ _ a b =>
    rw [mul_add, mul_smul_comm, mul_smul_comm]
    exact .linear c d a b
  | @times p z _ d a =>
    have h := (totalDegree_mul q (X z * p)).trans (by omega : _ ≤ E)
    rw [mul_left_comm] at h ⊢
    exact .times z a h

end Ramsey.Capacity
