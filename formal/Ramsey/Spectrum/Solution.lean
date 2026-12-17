module
public import Ramsey.Spectrum.Monomials
public import Ramsey.Spectrum.Samples

/-! # The same deterministic prefix test realizes the prescribed list over all fields -/

@[expose] public section
noncomputable section
namespace Ramsey.Spectrum

theorem sampling_solution : SamplingGoal := by
  intro n l D hd
  obtain ⟨g,w,s,r,h,hb,rfl,hr,_,hs,hw,hl⟩ := hd
  obtain ⟨L⟩ := exists_layout hb hr hs hw
  exact ⟨L.inputs,fun F _ => L.criterion.trans (arithmetic hl)⟩

theorem graph_solution : GraphGoal := graph_of_sampling sampling_solution

theorem prefix_solution : PrefixGoal := prefix_of_graph graph_solution

end Ramsey.Spectrum
