module
public import Ramsey.CoreCost.Fibres

/-! # A uniform allocation to the assignments sharing a prescribed subtuple -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I V : Type} {S T : Finset I} {π : I → ℕ} {i j : I}
  {W B : Table I V} {m C Z : ℝ} {q : I → V → ℝ} {x : I → V}

variable [Fintype I] [Fintype V] {w : (I → V) → ℝ} {a : I → V}

def fibre (w : (I → V) → ℝ) (S : Finset I) (a : I → V) : Finset (I → V) :=
  univ.filter fun x => (∀ i ∈ S, x i = a i) ∧ w x ≠ 0

theorem in_fibre : x ∈ fibre w S a ↔ (∀ i ∈ S, x i = a i) ∧ w x ≠ 0 := by
  simp [fibre]

theorem fibre_same {X : Finset (I → V)} (h : X ⊆ fibre w S a) : Same X S := by
  intro x hx y hy i hi
  exact ((in_fibre.mp (h hx)).1 i hi).trans ((in_fibre.mp (h hy)).1 i hi).symm

theorem proj_on (w : (I → V) → ℝ) (S : Finset I) (a : I → V) (e : ℝ) :
    cylinder w S a * e = ∑ x ∈ fibre w S a, w x * e := by
  rw [cylinder,sum_mul,fibre,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : w x = 0
  · simp [h]
  simp [flag,h,ite_mul]

theorem volume (hd : Data q W B w Z) (hc : 0 ≤ C) {X : Finset (I → V)}
    (hX : X ⊆ fibre w S a) (hπ : Set.InjOn π ↑(Sᶜ))
    (hn : ∀ x ∈ X, ∀ i ∈ Sᶜ, Normal q W m C x (preceding S Sᶜ π i) i)
    (e L : ℝ)
    (hb : ∀ x ∈ X, mass (sample B x) S + excess (sample B x) m S Sᶜ π + e ≤ L) :
    (∑ x ∈ X, w x * (2:ℝ)^e) ≤
    Z * (∏ i ∈ S, q i (a i)) * (2:ℝ)^L * C^(Sᶜ).card := by
  have hs : Disjoint S Sᶜ := disjoint_compl_right
  have hu : S ∪ Sᶜ = univ := by simp
  have hn' := eliminate hd.init hd.mult hc (fibre_same hX)
    (fun i => by rw [hu]; exact mem_univ i) hπ hn
  have hp : 0 ≤ Z * (∏ i ∈ S, q i (a i)) :=
    mul_nonneg hd.coeff (prod_nonneg fun _ _ => hd.init _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hn' (mul_nonneg hp (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨hx',hw⟩ := in_fibre.mp (hX hx)
  have hf := factor (hd.ok x hw) m hs hπ q
  rw [hu,prod_congr (s₂:=S) (f:=fun i => q i (x i)) (g:=fun i => q i (a i)) rfl
    (fun i hi => by rw [hx' i hi])] at hf
  apply (mul_le_mul_of_nonneg_right (hd.density x hw) (by positivity : 0 ≤ (2:ℝ)^e)).trans
  rw [mul_assoc Z (∏ i, _),hf]
  refine le_trans (b:=Z * (∏ i ∈ S, q i (a i)) *
    (2:ℝ)^(mass (sample B x) S + excess (sample B x) m S Sᶜ π + e) *
    part q W m S Sᶜ π x) ?_ ?_
  · conv_rhs => rw [Real.rpow_add (by norm_num)]
    exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hb x hx)) hp)
      (part_pos hd.init hd.mult _ _ _ _ _)

end Ramsey.CoreCost
