module
public import Ramsey.CoreMix.RegimeGoal
public import Ramsey.ReserveJanson.Sparse
public import Ramsey.ReserveJanson.Graph
public import Ramsey.UniformMatrix.Weighted

/-! # Uniform over all covers and choices of the record on one graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (bucketSize)
open scoped Topology

theorem mean_cast {X : Type} {i j : Fintype X} (g : X → ℝ) :
    (@Finset.univ X i).expect g = (@Finset.univ X j).expect g := by
  rw [Subsingleton.elim i j]

theorem weighted {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2^m →
      (𝔼 g : BitsGraph V, flag (¬ ∀ c, Weighted g c (2^m) a)) ≤ ε := by
  have ht := (weightedResult a ha)
  have hu : Tendsto (fun n : ℕ => (n:ℝ)^(-a/8)) atTop (𝓝 0) := by
    simpa only [neg_div,Function.comp_def] using (tendsto_rpow_neg_atTop (y:=a/8) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hm := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2)
  filter_upwards [hm.eventually ht,hm.eventually (hu.eventually_le_const hε)] with m h h'
  intro V _ _ hv
  apply le_trans _ ((h V hv).trans h')
  exact le_of_eq (mean_cast _)

theorem typical_of (hscale : ScaleGoal) (hpart : StableBiasedGoal) : TypicalGoal := by
  intro d hd hd' ε hε
  obtain ⟨s⟩ := hscale d hd hd'
  obtain ⟨ha,hν,hτ,hτ',hγ⟩ := s.good
  obtain ⟨M,hs⟩ := hpart s.ν hν
  obtain ⟨ζ,L,f,hζ,hζ',hf⟩ := s.choose M
  have hr := ReserveJanson.graph 48 3 s.a s.τ s.γ ζ bucketSize L
    (by norm_num) hτ hτ' hγ hζ hζ'
    (by filter_upwards [hf,ReserveJanson.bucket_size] with m hh hn; exact ⟨hn.2.1,hh.1⟩)
    (ε/2) (by positivity)
  filter_upwards [hs,hf,hr,weighted ha (show 0 < ε/2 by positivity)] with m hc h ho hw
  obtain ⟨_,r,he,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨L m,M,f m,s.a,r,?_,?_⟩
  · rw [he]
    exact fun {_ _} => hc r.positive.2.1
  intro V _ _ hV
  specialize hw V hV
  specialize ho V hV
  apply le_trans _ ((add_le_add hw ho).trans (by linarith))
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro g _
  unfold Typical
  rw [h₁,h₂,h₃,h₄]
  unfold ReserveJanson.Exceptional
  unfold flag
  split_ifs <;> norm_num1
  all_goals tauto

end Ramsey.CoreMix
