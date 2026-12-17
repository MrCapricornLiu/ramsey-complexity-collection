module
public import Ramsey.Capacity.Interpolate

/-! # Weighted unary exclusions and parameterized subproofs -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m D d b n : ℕ} {F : Type} [Field F]
variable {A : Prem m F} {p M : Poly m F}
variable {i j : Positions m} {S T : Set (Vert m)}
variable {f : Vert m → F} {x y : Vert m}

/-- Unary exclusions in a single position, under an arbitrary multiplier. -/
def Allowed (A : Prem m F) (D : ℕ) (M : Poly m F) (i : Positions m)
    (S : Set (Vert m)) : Prop :=
  ∀ x ∉ S, PC A D (M * ind F i x)

/-- A capacity statement already quantifies over outer multipliers. It
supplies a derivation of the multiplier when the number of available
positions exceeds the capacity. -/
def Cap (A : Prem m F) (S : Set (Vert m)) (n b : ℕ) : Prop :=
  ∀ I : Finset (Positions m), n < I.card →
  ∀ M : Poly m F, ∀ D, M.totalDegree + b ≤ D →
  (∀ i ∈ I, Allowed A D M i S) → PC A D M

theorem Allowed.mono (h : Allowed A D M i S) (hst : S ⊆ T) : Allowed A D M i T :=
  fun x hx => h x fun e => hx (hst e)

theorem Cap.relax (h : Cap A S n b) {a c : ℕ} (hn : n ≤ a) (hb : b ≤ c) :
    Cap A S a c :=
  fun I hi M D hd => h I (hn.trans_lt hi) M D (by omega)

theorem Cap.restrict (h : Cap A T n b) (hst : S ⊆ T) : Cap A S n b := by
  intro I hi M D hd H
  exact h I hi M D hd fun i he => (H i he).mono hst

theorem Cap.run (h : Cap A Set.univ n b) (hn : n < 3*m) : PC A b 1 := by
  exact h univ (by simpa [Positions] using hn) 1 b (by simp) fun _ _ _ hx => (hx trivial).elim

theorem split_ind (i : Positions m) (h : ∀ x, PC A D (M * ind F i x)) : PC A D M := by
  have H : PC A D (∑ x, M * ind F i x) :=
    sum_induction_nonempty _ _ (fun _ _ => plus) univ_nonempty (fun x _ => h x)
  rwa [← Finset.mul_sum, sum_ind, mul_one] at H

theorem cap_empty (A : Prem m F) (b : ℕ) : Cap A ∅ 0 b := by
  intro I hi M D _ H
  obtain ⟨i,hi⟩ := card_pos.mp hi
  exact split_ind i fun x => H i hi x (by simp)

theorem propagate (h : PC A D (M * ind F i x)) (hp : p.totalDegree ≤ d)
    (hd : M.totalDegree + d + 2*m ≤ D) : PC A D (M * p * ind F i x) := by
  rw [mul_right_comm]
  apply mulRight h
  have := totalDegree_mul M (ind F i x)
  have := ind_deg F i x
  omega

theorem Allowed.weight (h : Allowed A D M i S) (hp : p.totalDegree ≤ d)
    (hd : M.totalDegree + d + 2*m ≤ D) : Allowed A D (M*p) i S :=
  fun x hx => propagate (h x hx) hp hd

theorem Acts.weighted (h : Acts i f d p) (x : Vert m)
    (hd : M.totalDegree + d + 2*m ≤ D) :
    PC A D (M * p * ind F i x - f x • (M * ind F i x)) := by
  have hp := h.onPoint (A:=A) (D:=D) (by omega) x
  have ht := mulLine hp M (by
    have := totalDegree_sub (p * ind F i x) (f x • ind F i x)
    have := totalDegree_mul p (ind F i x)
    have := totalDegree_smul_le (f x) (ind F i x)
    have := ind_deg F i x
    have := h.degree
    omega)
  rwa [mul_sub, ← mul_assoc, mul_smul_comm] at ht

theorem Acts.vanish (h : Acts i f d p) (hx : f x = 0)
    (hd : M.totalDegree + d + 2*m ≤ D) : PC A D (M * p * ind F i x) := by
  simpa only [hx, zero_smul, sub_zero] using h.weighted (A:=A) x hd

theorem Acts.recover (h : Acts i f d p) (hx : f x ≠ 0)
    (hd : M.totalDegree + d + 2*m ≤ D) (hm : PC A D (M*p)) :
    PC A D (M * ind F i x) := by
  have h₁ := mulRight hm (ind F i x) (by
    have := totalDegree_mul M p
    have := ind_deg F i x
    have := h.degree
    omega)
  have h₂ := minus h₁ (h.weighted x hd)
  rw [sub_sub_cancel] at h₂
  simpa only [inv_smul_smul₀ hx] using scaleLine (f x)⁻¹ h₂

/-- If every permitted label in the support conflicts with a fixed
label in a different position, the test excludes that label there. -/
theorem Acts.kill (h : Acts i f d p) (hi : Allowed A D M i S)
    (hd : M.totalDegree + d + 3*m ≤ D)
    (bad : ∀ x ∈ S, f x ≠ 0 → forbid i j x y ∈ A) :
    PC A D (M*p * ind F j y) := by
  apply split_ind i
  intro x
  by_cases hx : x ∈ S
  · by_cases hz : f x = 0
    · have H := h.vanish (A:=A) (M:=M * ind F j y) (D:=D) hz (by
        have := totalDegree_mul M (ind F j y)
        have := ind_deg F j y
        omega)
      convert H using 1
      ring
    have hc : (forbid (F:=F) i j x y).totalDegree ≤ 2*m := by
      unfold forbid
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add (ind_deg F i x)
        (ind_deg F j y)).trans (by omega))
    have hp := PC.input (A:=A) (D:=D) (bad x hx hz) (by omega)
    have ht := mulLine hp (M*p) (by
      have := totalDegree_mul M p
      have := h.degree
      omega)
    convert ht using 1
    unfold ind forbid
    ring
  rw [mul_right_comm]
  have hc := propagate (hi x hx) h.degree (by omega)
  apply mulRight hc
  have := totalDegree_mul (M*p) (ind F i x)
  have := totalDegree_mul M p
  have := ind_deg F i x
  have := ind_deg F j y
  have := h.degree
  omega

end Ramsey.Capacity
