module
public import Ramsey.CoreTree.Lower
public import Ramsey.CoreTree.Upper
public import Ramsey.CoreTree.Ratio

/-! # Simultaneous near-optimality of the unshared trees -/

@[expose] public section
noncomputable section
open Finset Filter BinaryRamsey
open scoped Classical BigOperators Topology
namespace Ramsey.CoreTree

variable {m : ℕ} {ε a : ℝ}

theorem optimal_at (hm : 0 < m) (ha : 0 < a) (ha' : a ≤ 1/9) (he : 6*a ≤ ε)
    {G : SimpleGraph (Vertex m)} (ht : Typical m G) (ho : ReserveJanson.Optimum m a G) :
    Optimal m ε G := by
  obtain ⟨u,hr,_,h⟩ := ho
  obtain ⟨hu,hl,hn⟩ := compare hm ha ha' he hr
  refine ⟨u,hu,hr.trans (by linarith only [ha,he]),hl,hn,?_⟩
  intro σ
  obtain ⟨hs,hf,hg⟩ := h σ
  exact ⟨hs,hf,fun g e => ⟨hg g e,lower (hg g e),(ht σ).2 g e⟩⟩

theorem optimal_error (hm : 0 < m) (ha : 0 < a) (ha' : a ≤ 1/9) (he : 6*a ≤ ε) :
    dist (𝔼 G : SimpleGraph (Vertex m), flag (Optimal m ε G)) 1 ≤
      dist (𝔼 G : SimpleGraph (Vertex m), flag (Typical m G)) 1 +
      dist (𝔼 G : SimpleGraph (Vertex m), flag (ReserveJanson.Optimum m a G)) 1 := by
  rw [dist_flag,dist_flag,dist_flag,← expect_add_distrib]
  apply expect_le_expect
  intro G _
  by_cases ht : Typical m G
  · by_cases ho : ReserveJanson.Optimum m a G
    · simp [flag,ht,ho,optimal_at hm ha ha' he ht ho]
    · unfold flag
      split_ifs <;> norm_num
  · unfold flag
    split_ifs <;> norm_num

theorem optimal (h : ReserveJanson.MinimumGoal) : OptimalGoal := by
  intro ε he
  let a := min (ε/6) (1/9)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha' : a ≤ 1/9 := min_le_right _ _
  have hh : 6 * a ≤ ε := (le_div_iff₀' (by norm_num : (0 : ℝ) < 6)).mp (min_le_left _ _)
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have hd' : 0 < δ/2 := by positivity
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp success (δ/2) hd',
    Metric.tendsto_nhds.mp (h a ha) (δ/2) hd'] with m hm ht ho
  exact (optimal_error hm ha ha' hh).trans_lt ((add_lt_add ht ho).trans_eq (by ring))

end Ramsey.CoreTree
