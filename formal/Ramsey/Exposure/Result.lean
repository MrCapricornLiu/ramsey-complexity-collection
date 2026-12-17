module
public import Ramsey.Exposure.Controlled

/-! # Uniform control of exceptional pairs in ordered layers -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

/-- The constants are uniform in the layer count, the ambient size
and the conditional labels. Only the mass field of RankBounds is used. -/
theorem result : Ramsey.Triangular.WitnessGoal := by
  intro D hD
  refine ⟨65536*(D+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^horizon)] with t ht
  intro hb r n hr hn hc b h
  obtain ⟨p,h₁⟩ := setup hD ht hr hn hc h
  exact ⟨shield t r n b,controlled p hb h₁⟩

end Ramsey.Exposure
