module
public import Ramsey.Expansion.Board
public import Ramsey.ExpansionGraph.Result
public import Ramsey.ExpansionEnd.Result

/-! # A single involution for all fields at small support -/

@[expose] public section
namespace Ramsey.Expansion

theorem result : Goal :=
  ExpansionEnd.finish ExpansionGraph.result board

end Ramsey.Expansion
