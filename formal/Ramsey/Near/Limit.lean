module
public import Ramsey.Near.Optima

/-! # Joint probability of a relative approximation in every labeling -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Filter Topology
namespace Ramsey.Near

theorem finite {m : ℕ} (hm : 65536 ≤ m) : 1-4*(1/2:ℝ)^m ≤ success m := by
  have h := solution m hm
  have e : 1 - success m = 𝔼 G : SimpleGraph (Vert m),
      flag (¬∀ u : Equiv.Perm (Vert m), Joint m (reindex u G)) := by
    unfold success
    rw [← Fintype.expect_const (ι:=SimpleGraph (Vert m)) (1:ℝ),← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro G _
    unfold flag
    split_ifs <;> norm_num1
  rw [sub_le_comm,e]
  refine le_trans ?_ h
  apply Finset.expect_le_expect
  intro G _
  apply flag_mono
  exact fun hb hh => hb (fun u => joint (by omega) (hh u))

theorem limit : LimitGoal := by
  refine ⟨fun _ h => finite h,?_⟩
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hlo : Tendsto (fun m : ℕ => 1 - 4*(1/2:ℝ)^m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hpow.const_mul 4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 65536] with m hm using finite hm
  refine Eventually.of_forall fun m => ?_
  change success m ≤ (1:ℝ)
  unfold success
  rw [← Fintype.expect_const (ι:=SimpleGraph (Vert m)) (1:ℝ)]
  apply Finset.expect_le_expect
  intro G _
  unfold flag
  split <;> norm_num

end Ramsey.Near
