module
public import Ramsey.CoreCost.Order

/-! # From two cut estimates to the conditioning bound -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type} {B F D P p : I → I → ℝ} {S U : Finset I}

theorem mono_mass {R L : I → I → ℝ} (h : ∀ i j, R i j ≤ L i j) (S : Finset I) :
    mass R S ≤ mass L S := by
  unfold mass
  gcongr
  exact h _ _

theorem add_mass (R L : I → I → ℝ) (S : Finset I) :
    mass (fun i j => R i j + L i j) S = mass R S + mass L S := by
  simp only [mass,sum_add_distrib]
  ring

theorem half_mass (h : ∀ i j, 2 * P i j ≤ D i j) (S : Finset I) :
    2 * mass P S ≤ mass D S := by
  have he := mono_mass h S
  unfold mass at *
  simp only [← mul_sum] at he
  linarith

theorem capacity_pair (hs : Disjoint S U) (h : ∀ i j, 2 * P i j ≤ D i j)
    (h' : ∀ i j, p i j + P i j ≤ D i j) :
    2*(mass p S + mass P (S ∪ U)) ≤ mass D S + mass D (S ∪ U) := by
  have ha := mono_mass h' S
  rw [add_mass] at ha
  have hh (X Y : Finset I) :
      2*(∑ i ∈ X, ∑ j ∈ Y, P i j) ≤ ∑ i ∈ X, ∑ j ∈ Y, D i j := by
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  unfold mass at *
  simp only [sum_union hs,sum_add_distrib]
  linarith only [ha,hh S U,hh U S,hh U U]

theorem on_union (hb : Kernel B) (m z E : ℝ) (S T : Finset I) (hm : 0 ≤ m)
    (hs : Disjoint S T) (hzm : z ≤ m)
    (hd : ∀ V ⊆ S ∪ T, mass D V ≤ z * V.card)
    (hB : ∀ V, |mass B V - mass P V| ≤ E)
    (hF : ∀ V, |mass F V - mass p V| ≤ E)
    (h : ∀ i j, 2*P i j ≤ D i j)
    (h' : ∀ i j, p i j + P i j ≤ D i j) :
    ∃ π, OrderOn T π ∧ mass F S + mass B S + excess B m S T π ≤ z * S.card + 2*E := by
  obtain ⟨π,U,hπ,hu,hc⟩ := order I B hb m S T hm hs
  have hs' := hs.mono_right hu
  refine ⟨π,hπ,?_⟩
  have hcu := hd (S ∪ U) (union_subset_union Subset.rfl hu)
  rw [card_union_of_disjoint hs',Nat.cast_add] at hcu
  linarith only [hc,(abs_le.mp (hB (S ∪ U))).2,(abs_le.mp (hF S)).2,
    capacity_pair hs' h h',hcu,hd S subset_union_left,
    mul_le_mul_of_nonneg_right hzm (Nat.cast_nonneg (α:=ℝ) U.card)]

theorem result : CapacityGoal := by
  intro I B F D P p hb m z E S T hm hs hzm hd hB hF h h'
  exact on_union hb m z E S T hm hs hzm (fun V _ => hd V) hB hF h h'

end Ramsey.CoreCost
