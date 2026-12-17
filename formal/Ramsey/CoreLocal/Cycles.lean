module
public import Ramsey.CoreLocal.Quad
public import Ramsey.CoreLocal.Four
public import Ramsey.CorePartition.Collision

/-! # Four-cycle comparison and simultaneous control of induced subgraphs -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition

theorem cycleBound : CycleGoal := by
  intro I V _ _ _ W B U H k A η D κ ζ x p w hw hm hk ha hη hD hc hf hmass hζ
  let h := Fintype.card I
  let G := growth h A
  let M := 65536*(h:ℝ)*(η+D*k)
  have hn : 0 ≤ G := zero_le_one.trans (growth_ge h ha)
  calc
    _ = 𝔼 i, 𝔼 j, 𝔼 l, 𝔼 r, observe w (fun z => cycle (sample B z - H) i j l r) := by
      simp only [observe, c4, mul_expect, ← expect_sum_comm]
    _ ≤ 𝔼 i, 𝔼 j, 𝔼 l, 𝔼 r, (G * (lifted p U i j l r + 1 + M +
        2*flag (¬ Distinct4 i j l r)) - (1-κ)) :=
      expect_le_expect fun i _ => expect_le_expect fun j _ => expect_le_expect fun l _ =>
        expect_le_expect fun r _ => quadruple hw hm hk ha hη hD hc hf hmass i j l r
    _ = G * (mixedC4 p U + 1 + M +
        2*(𝔼 i : I, 𝔼 j : I, 𝔼 l : I, 𝔼 r : I, flag (¬ Distinct4 i j l r))) - (1-κ) := by
      simp only [mixedC4, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
    _ ≤ G * (ζ + 1 + M + 2*(6/(h:ℝ))) - (1-κ) := by
      have hr := collision I
      exact sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (add_le_add hζ le_rfl) le_rfl)
        (mul_le_mul_of_nonneg_left hr (by norm_num))) hn) le_rfl
    _ = _ := by unfold loss G h M; ring

theorem induced : InducedGoal := by
  intro I V _ _ _ W B U H k A η D κ ζ x p w hw hm hk ha hη hD hc hf hmass hζ θ ht
  have hupper := cycleBound hw hm hk ha hη hD hc hf hmass hζ
  let E := fun z => ∃ S : Finset I, θ*(Fintype.card I : ℝ)^2 <
      |mass (sample B z) S - mass H S|
  rw [le_div_iff₀ (by positivity), event, sum_mul]
  refine le_trans (sum_le_sum fun z _ => ?_) hupper
  have hs (i j : I) : (sample B z - H) i j = (sample B z - H) j i := by
    simp only [Pi.sub_apply, sample, hm.symm i j, hm.target i j]
  change w z * flag (E z) * (16*θ^4) ≤ w z * c4 (sample B z - H)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hf.nonneg _)
  by_cases hz : E z
  · rw [flag, ite_eq_left hz, one_mul]
    obtain ⟨S, hs'⟩ := hz
    exact c4_of_mass hs ht hs'
  · rw [flag, ite_eq_right hz, zero_mul]
    exact c4_nonneg hs

end Ramsey.CoreLocal
