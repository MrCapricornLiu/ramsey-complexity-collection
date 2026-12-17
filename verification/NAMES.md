# Appendix names

Each short name links to its first occurrence in the paper's formalization appendix. The next column gives the full Lean name and a link to the declaration or its enclosing structure. The last column marks pairs in the paper's profiles and otherwise reports the Lean declaration kind. The table omits profile names, namespaces, file names, universe notation and standard axioms.

[C1](#c1) · [C2](#c2) · [C3](#c3) · [C4](#c4) · [C5](#c5) · [C5K](#c5k) · [C5R](#c5r) · [C6](#c6)

## C1

| In the paper | Lean declaration | Role |
| --- | --- | --- |
| [`IsInput`](../papers/C1/source/verification.tex#L12) | [`BinaryRamsey.Branch.IsInput`](../formal/Ramsey/BranchSyntax.lean#L43-L44) | def |
| [`LiteralTree`](../papers/C1/source/verification.tex#L14) | [`BinaryRamsey.Branch.LiteralTree`](../formal/Ramsey/Palette/Compile.lean#L20-L30) | ind |
| [`Refutation`](../papers/C1/source/verification.tex#L16) | [`BinaryRamsey.Branch.Refutation`](../formal/Ramsey/BranchSyntax.lean#L49-L57) | ind |
| [`Parity.Refutation`](../papers/C1/source/verification.tex#L18) | [`Ramsey.Parity.Refutation`](../formal/Ramsey/Parity.lean#L39-L46) | ind |
| [`Parity.cliqueLeaf`](../papers/C1/source/verification.tex#L19) | [`Ramsey.Parity.cliqueLeaf`](../formal/Ramsey/BranchSemantic.lean#L20-L24) | def |
| [`PC`](../papers/C1/source/verification.tex#L22) | [`Ramsey.PC`](../formal/Ramsey/Calculus.lean#L12-L20) | ind |
| [`cliqueInputs`](../papers/C1/source/verification.tex#L22) | [`Ramsey.cliqueInputs`](../formal/Ramsey/BranchPC.lean#L12-L16) | def |
| [`TreeProfile.result`](../papers/C1/source/verification.tex#L43) | [`Ramsey.TreeProfile.result`](../formal/Ramsey/TreeProfile/Result.lean#L10-L11) | paired proof |
| [`TreeProfile.Goal`](../papers/C1/source/verification.tex#L43) | [`Ramsey.TreeProfile.Goal`](../formal/Ramsey/TreeProfile/Goal.lean#L42-L44) | paired goal |
| [`Palette.Maximum.tradeoff`](../papers/C1/source/verification.tex#L45) | [`Ramsey.Palette.Maximum.tradeoff`](../formal/Ramsey/Palette/MaximumSolution.lean#L84-L90) | paired proof |
| [`Palette.Maximum.Goal`](../papers/C1/source/verification.tex#L45) | [`Ramsey.Palette.Maximum.Goal`](../formal/Ramsey/Palette/MaximumChallenge.lean#L58-L61) | paired goal |
| [`TreeUpper.result`](../papers/C1/source/verification.tex#L47) | [`Ramsey.TreeUpper.result`](../formal/Ramsey/TreeUpper/Result.lean#L49-L52) | paired proof |
| [`TreeProfile.UpperGoal`](../papers/C1/source/verification.tex#L47) | [`Ramsey.TreeProfile.UpperGoal`](../formal/Ramsey/TreeProfile/Goal.lean#L19-L24) | paired goal |
| [`Capacity.result`](../papers/C1/source/verification.tex#L49) | [`Ramsey.Capacity.result`](../formal/Ramsey/Capacity/Result.lean#L21-L26) | paired proof |
| [`Capacity.Goal`](../papers/C1/source/verification.tex#L49) | [`Ramsey.Capacity.Goal`](../formal/Ramsey/Capacity/Goal.lean#L19-L24) | paired goal |
| [`Expansion.result`](../papers/C1/source/verification.tex#L51) | [`Ramsey.Expansion.result`](../formal/Ramsey/Expansion/Result.lean#L11-L12) | paired proof |
| [`Expansion.Goal`](../papers/C1/source/verification.tex#L51) | [`Ramsey.Expansion.Goal`](../formal/Ramsey/Expansion/Goal.lean#L19-L26) | paired goal |
| [`Expansion.board`](../papers/C1/source/verification.tex#L53) | [`Ramsey.Expansion.board`](../formal/Ramsey/Expansion/Board.lean#L68-L77) | paired proof |
| [`Expansion.BoardGoal`](../papers/C1/source/verification.tex#L53) | [`Ramsey.Expansion.BoardGoal`](../formal/Ramsey/Expansion/BoardGoal.lean#L24-L30) | paired goal |
| [`ExpansionGraph.result`](../papers/C1/source/verification.tex#L55) | [`Ramsey.ExpansionGraph.result`](../formal/Ramsey/ExpansionGraph/Result.lean#L80-L86) | paired proof |
| [`ExpansionGraph.Goal`](../papers/C1/source/verification.tex#L55) | [`Ramsey.ExpansionGraph.Goal`](../formal/Ramsey/ExpansionGraph/Goal.lean#L23-L26) | paired goal |
| [`Palette.original`](../papers/C1/source/verification.tex#L66) | [`Ramsey.Palette.original`](../formal/Ramsey/Palette/Result.lean#L41-L47) | thm |
| [`Palette.sensitivity`](../papers/C1/source/verification.tex#L67) | [`Ramsey.Palette.sensitivity`](../formal/Ramsey/Palette/Result.lean#L49-L59) | thm |
| [`Palette.baseline`](../papers/C1/source/verification.tex#L70) | [`Ramsey.Palette.baseline`](../formal/Ramsey/Palette/Swap.lean#L27-L36) | thm |
| [`Palette.rich_packed_half`](../papers/C1/source/verification.tex#L73) | [`Ramsey.Palette.rich_packed_half`](../formal/Ramsey/Palette/Pack.lean#L77-L80) | thm |
| [`Palette.Rich.detects`](../papers/C1/source/verification.tex#L74) | [`Ramsey.Palette.Rich.detects`](../formal/Ramsey/Palette/Detection.lean#L68-L71) | thm |
| [`Palette.Rich.regular`](../papers/C1/source/verification.tex#L75) | [`Ramsey.Palette.Rich.regular`](../formal/Ramsey/Palette/Detection.lean#L77-L82) | thm |
| [`Palette.Section.pc`](../papers/C1/source/verification.tex#L76) | [`Ramsey.Palette.Section.pc`](../formal/Ramsey/Palette/Restriction.lean#L88-L93) | thm |
| [`Palette.Section.affine`](../papers/C1/source/verification.tex#L76) | [`Ramsey.Palette.Section.affine`](../formal/Ramsey/Palette/Initial.lean#L69-L76) | thm |
| [`TreeUpper.by_changes`](../papers/C1/source/verification.tex#L78) | [`Ramsey.TreeUpper.by_changes`](../formal/Ramsey/TreeUpper/Result.lean#L29-L47) | thm |
| [`TreeProfile.OneHot.size`](../papers/C1/source/verification.tex#L80) | [`Ramsey.TreeProfile.OneHot.size`](../formal/Ramsey/TreeProfile/Restricted.lean#L62-L69) | thm |
| [`TreeProfile.diagonal_bound`](../papers/C1/source/verification.tex#L82) | [`Ramsey.TreeProfile.diagonal_bound`](../formal/Ramsey/TreeProfile/Diagonal.lean#L64-L70) | thm |
| [`ExpansionEnd.baseline`](../papers/C1/source/verification.tex#L85) | [`Ramsey.ExpansionEnd.baseline`](../formal/Ramsey/ExpansionEnd/Baseline.lean#L50-L64) | thm |
| [`Capacity.upper`](../papers/C1/source/verification.tex#L86) | [`Ramsey.Capacity.upper`](../formal/Ramsey/Capacity/Actual.lean#L56-L69) | thm |
| [`Capacity.Board.reduce`](../papers/C1/source/verification.tex#L89) | [`Ramsey.Capacity.Board.reduce`](../formal/Ramsey/Capacity/Recursion.lean#L43-L95) | thm |
| [`Capacity.Board.middle`](../papers/C1/source/verification.tex#L89) | [`Ramsey.Capacity.Board.middle`](../formal/Ramsey/Capacity/Root.lean#L76-L100) | thm |
| [`ExpansionGraph.exists_expand`](../papers/C1/source/verification.tex#L90) | [`Ramsey.ExpansionGraph.exists_expand`](../formal/Ramsey/ExpansionGraph/Result.lean#L71-L78) | thm |
| [`Expansion.collapse_mul`](../papers/C1/source/verification.tex#L92) | [`Ramsey.Expansion.collapse_mul`](../formal/Ramsey/Expansion/Collapse.lean#L111-L123) | thm |
| [`Expansion.weights_exist`](../papers/C1/source/verification.tex#L92) | [`Ramsey.Expansion.weights_exist`](../formal/Ramsey/Expansion/Weights.lean#L24-L43) | thm |
| [`Expansion.board_invariant`](../papers/C1/source/verification.tex#L93) | [`Ramsey.Expansion.board_invariant`](../formal/Ramsey/Expansion/Board.lean#L42-L66) | thm |
| [`ExpansionEnd.realize`](../papers/C1/source/verification.tex#L95) | [`Ramsey.ExpansionEnd.realize`](../formal/Ramsey/ExpansionEnd/Realize.lean#L27-L58) | thm |
| [`ExpansionEnd.finish`](../papers/C1/source/verification.tex#L95) | [`Ramsey.ExpansionEnd.finish`](../formal/Ramsey/ExpansionEnd/Result.lean#L37-L53) | thm |

## C2

| In the paper | Lean declaration | Role |
| --- | --- | --- |
| [`ordered_range`](../papers/C2/source/verification.tex#L19) | [`Ramsey.Unary.ordered_range`](../formal/Ramsey/Unary/Range.lean#L31-L45) | paired proof |
| [`robust_range`](../papers/C2/source/verification.tex#L19) | [`Ramsey.Unary.robust_range`](../formal/Ramsey/Unary/RobustOrder.lean#L54-L92) | paired proof |
| [`any_size`](../papers/C2/source/verification.tex#L21) | [`Ramsey.Unary.any_size`](../formal/Ramsey/Unary/Any.lean#L40-L71) | paired proof |
| [`plain_range`](../papers/C2/source/verification.tex#L21) | [`Ramsey.Unary.plain_range`](../formal/Ramsey/Unary/Range.lean#L11-L19) | paired proof |
| [`half`](../papers/C2/source/verification.tex#L24) | [`Ramsey.Unary.half`](../formal/Ramsey/Unary/Half.lean#L89-L115) | paired proof |
| [`OrderRate.ordered_half`](../papers/C2/source/verification.tex#L26) | [`Ramsey.Unary.OrderRate.ordered_half`](../formal/Ramsey/Unary/OrderRate.lean#L65-L89) | paired proof |
| [`Pairs.moment`](../papers/C2/source/verification.tex#L28) | [`Ramsey.Unary.Pairs.moment`](../formal/Ramsey/Unary/MomentBound.lean#L58-L78) | paired proof |
| [`Pairs.robust`](../papers/C2/source/verification.tex#L28) | [`Ramsey.Unary.Pairs.robust`](../formal/Ramsey/Unary/Robust.lean#L52-L76) | paired proof |
| [`hitting`](../papers/C2/source/verification.tex#L30) | [`Ramsey.Unary.hitting`](../formal/Ramsey/Unary/Local.lean#L17-L19) | paired proof |
| [`counting`](../papers/C2/source/verification.tex#L30) | [`Ramsey.Unary.counting`](../formal/Ramsey/Unary/Local.lean#L21-L23) | paired proof |
| [`compile_vertex`](../papers/C2/source/verification.tex#L32) | [`Ramsey.Unary.compile_vertex`](../formal/Ramsey/Unary/Compilation.lean#L92-L94) | paired proof |
| [`Small.upper`](../papers/C2/source/verification.tex#L32) | [`Ramsey.Unary.Small.upper`](../formal/Ramsey/Unary/Upper.lean#L181-L192) | paired proof |
| [`Ramsey.descend`](../papers/C2/source/verification.tex#L34) | [`Ramsey.descend`](../formal/Ramsey/Descent.lean#L118-L147) | thm |
| [`link_theorem`](../papers/C2/source/verification.tex#L34) | [`Ramsey.Unary.link_theorem`](../formal/Ramsey/Unary/Local.lean#L12-L15) | paired proof |
| [`sharp`](../papers/C2/source/verification.tex#L36) | [`Ramsey.Unary.sharp`](../formal/Ramsey/Unary/Sharp.lean#L29-L48) | paired proof |
| [`fixed`](../papers/C2/source/verification.tex#L38) | [`Ramsey.Unary.fixed`](../formal/Ramsey/Unary/Fixed.lean#L70-L74) | paired proof |
| [`plain`](../papers/C2/source/verification.tex#L38) | [`Ramsey.Unary.plain`](../formal/Ramsey/Unary/Fixed.lean#L76-L88) | paired proof |
| [`sorted`](../papers/C2/source/verification.tex#L38) | [`Ramsey.Unary.sorted`](../formal/Ramsey/Unary/Ordered.lean#L38-L44) | paired proof |
| [`Pairs.covers`](../papers/C2/source/verification.tex#L40) | [`Ramsey.Unary.Pairs.covers`](../formal/Ramsey/Unary/Hits.lean#L111-L114) | paired proof |
| [`actual_edit`](../papers/C2/source/verification.tex#L40) | [`Ramsey.Unary.actual_edit`](../formal/Ramsey/Unary/Actual.lean#L69-L88) | paired proof |
| [`ceiling`](../papers/C2/source/verification.tex#L42) | [`Ramsey.Unary.ceiling`](../formal/Ramsey/Unary/Endpoints.lean#L66-L69) | paired proof |
| [`Pairs.level`](../papers/C2/source/verification.tex#L42) | [`Ramsey.Unary.Pairs.level`](../formal/Ramsey/Unary/Level.lean#L66-L81) | paired proof |
| [`vertex_iff`](../papers/C2/source/verification.tex#L44) | [`Ramsey.Unary.vertex_iff`](../formal/Ramsey/Unary/Endpoints.lean#L13-L54) | paired proof |
| [`Pairs.small_characteristic`](../papers/C2/source/verification.tex#L44) | [`Ramsey.Unary.Pairs.small_characteristic`](../formal/Ramsey/Unary/Congruence.lean#L40-L78) | paired proof |
| [`Proves`](../papers/C2/source/verification.tex#L50) | [`Ramsey.Unary.Proves`](../formal/Ramsey/Unary/Model.lean#L62-L72) | ind |
| [`ProofList.Lines`](../papers/C2/source/verification.tex#L56) | [`Ramsey.Unary.ProofList.Lines`](../formal/Ramsey/Unary/ActualGoal.lean#L25-L28) | ind |
| [`actual_list`](../papers/C2/source/verification.tex#L58) | [`Ramsey.Unary.actual_list`](../formal/Ramsey/Unary/Actual.lean#L49-L52) | paired proof |
| [`actual_vertex`](../papers/C2/source/verification.tex#L59) | [`Ramsey.Unary.actual_vertex`](../formal/Ramsey/Unary/Actual.lean#L54-L63) | paired proof |
| [`Sequence`](../papers/C2/source/verification.tex#L61) | [`Ramsey.Unary.Sequence`](../formal/Ramsey/Unary/Sequence.lean#L166-L171) | ind |
| [`CountProves`](../papers/C2/source/verification.tex#L67) | [`Ramsey.Unary.CountProves`](../formal/Ramsey/Unary/Count.lean#L23-L37) | ind |
| [`count_to_positions`](../papers/C2/source/verification.tex#L67) | [`Ramsey.Unary.count_to_positions`](../formal/Ramsey/Unary/Count.lean#L175-L183) | thm |
| [`compile_proof`](../papers/C2/source/verification.tex#L69) | [`Ramsey.Unary.compile_proof`](../formal/Ramsey/Unary/Compilation.lean#L81-L90) | paired proof |
| [`regular_of_extend`](../papers/C2/source/verification.tex#L82) | [`Ramsey.Unary.regular_of_extend`](../formal/Ramsey/Unary/Exact.lean#L101-L107) | thm |
| [`hit_of_regular`](../papers/C2/source/verification.tex#L86) | [`Ramsey.Unary.hit_of_regular`](../formal/Ramsey/Unary/Operand.lean#L322-L333) | thm |
| [`prune`](../papers/C2/source/verification.tex#L87) | [`Ramsey.Unary.prune`](../formal/Ramsey/Unary/Prune.lean#L189-L221) | thm |
| [`Pairs.double_cover`](../papers/C2/source/verification.tex#L90) | [`Ramsey.Unary.Pairs.double_cover`](../formal/Ramsey/Unary/Deleted.lean#L28-L37) | thm |
| [`Pairs.deleted_bound`](../papers/C2/source/verification.tex#L92) | [`Ramsey.Unary.Pairs.deleted_bound`](../formal/Ramsey/Unary/Deleted.lean#L41-L69) | thm |

## C3

| In the paper | Lean declaration | Role |
| --- | --- | --- |
| [`dense`](../papers/C3/source/verification.tex#L21) | [`Ramsey.Transversal.dense`](../formal/Ramsey/Transversal/Lower.lean#L22-L23) | paired proof |
| [`ambient_dense`](../papers/C3/source/verification.tex#L21) | [`Ramsey.Transversal.ambient_dense`](../formal/Ramsey/Transversal/Wide.lean#L55-L58) | paired proof |
| [`upper`](../papers/C3/source/verification.tex#L23) | [`Ramsey.Transversal.upper`](../formal/Ramsey/Transversal/Sharp.lean#L15-L15) | paired proof |
| [`ambient_upper`](../papers/C3/source/verification.tex#L23) | [`Ramsey.Transversal.ambient_upper`](../formal/Ramsey/Transversal/Sharp.lean#L17-L18) | paired proof |
| [`order`](../papers/C3/source/verification.tex#L25) | [`Ramsey.Transversal.order`](../formal/Ramsey/Transversal/Order.lean#L163-L170) | paired proof |
| [`fill`](../papers/C3/source/verification.tex#L25) | [`Ramsey.Transversal.fill`](../formal/Ramsey/Transversal/Fill.lean#L237-L272) | paired proof |
| [`sampling`](../papers/C3/source/verification.tex#L25) | [`Ramsey.Transversal.sampling`](../formal/Ramsey/Transversal/Lower.lean#L19-L20) | paired proof |
| [`template`](../papers/C3/source/verification.tex#L27) | [`Ramsey.Transversal.template`](../formal/Ramsey/Transversal/Template.lean#L19-L45) | paired proof |
| [`moment`](../papers/C3/source/verification.tex#L27) | [`Ramsey.Transversal.moment`](../formal/Ramsey/Transversal/Moment.lean#L253-L256) | paired proof |
| [`ambient_moment`](../papers/C3/source/verification.tex#L27) | [`Ramsey.Transversal.ambient_moment`](../formal/Ramsey/Transversal/Moment.lean#L236-L251) | paired proof |
| [`CoreMix.minimum`](../papers/C3/source/verification.tex#L55) | [`Ramsey.CoreMix.minimum`](../formal/Ramsey/CoreMix/Result.lean#L22-L22) | paired proof |
| [`CoreMix.thin`](../papers/C3/source/verification.tex#L57) | [`Ramsey.CoreMix.thin`](../formal/Ramsey/CoreMix/Result.lean#L18-L18) | paired proof |
| [`ReserveJanson.index_upper`](../papers/C3/source/verification.tex#L59) | [`Ramsey.ReserveJanson.index_upper`](../formal/Ramsey/ReserveJanson/FirstPositions.lean#L59-L62) | paired proof |
| [`ReserveJanson.prefix_bound`](../papers/C3/source/verification.tex#L61) | [`Ramsey.ReserveJanson.prefix_bound`](../formal/Ramsey/ReserveJanson/Prefix.lean#L38-L44) | paired proof |
| [`ReserveJanson.balance`](../papers/C3/source/verification.tex#L61) | [`Ramsey.ReserveJanson.balance`](../formal/Ramsey/ReserveJanson/Balance.lean#L48-L65) | paired proof |
| [`CoreMix.localized`](../papers/C3/source/verification.tex#L63) | [`Ramsey.CoreMix.localized`](../formal/Ramsey/CoreMix/Result.lean#L20-L20) | paired proof |
| [`ReserveJanson.rates_limit`](../papers/C3/source/verification.tex#L65) | [`Ramsey.ReserveJanson.rates_limit`](../formal/Ramsey/ReserveJanson/Approx.lean#L71-L95) | paired proof |
| [`CoreMix.stability`](../papers/C3/source/verification.tex#L67) | [`Ramsey.CoreMix.stability`](../formal/Ramsey/CoreMix/Result.lean#L24-L24) | paired proof |
| [`CorePartition.stable_biased`](../papers/C3/source/verification.tex#L69) | [`Ramsey.CorePartition.stable_biased`](../formal/Ramsey/CorePartition/Stable.lean#L59-L59) | paired proof |
| [`UniformMatrix.weightedResult`](../papers/C3/source/verification.tex#L69) | [`Ramsey.UniformMatrix.weightedResult`](../formal/Ramsey/UniformMatrix/Weighted.lean#L14-L24) | paired proof |
| [`ReserveJanson.graph`](../papers/C3/source/verification.tex#L70) | [`Ramsey.ReserveJanson.graph`](../formal/Ramsey/ReserveJanson/Graph.lean#L28-L42) | paired proof |
| [`CoreFlow.draw`](../papers/C3/source/verification.tex#L72) | [`Ramsey.CoreFlow.draw`](../formal/Ramsey/CoreFlow/Draw.lean#L44-L62) | paired proof |
| [`CoreMix.joint`](../papers/C3/source/verification.tex#L72) | [`Ramsey.CoreMix.joint`](../formal/Ramsey/CoreMix/Finite.lean#L14-L14) | paired proof |
| [`CoreMix.combine`](../papers/C3/source/verification.tex#L73) | [`Ramsey.CoreMix.combine`](../formal/Ramsey/CoreMix/Finite.lean#L16-L16) | paired proof |
| [`CoreRates.result`](../papers/C3/source/verification.tex#L73) | [`Ramsey.CoreRates.result`](../formal/Ramsey/CoreRates/Result.lean#L15-L16) | paired proof |

## C4

| In the paper | Lean declaration | Role |
| --- | --- | --- |
| [`ResPC`](../papers/C4/source/verification.tex#L10) | [`Ramsey.ResPC`](../formal/Ramsey/ResPC.lean#L22-L31) | ind |
| [`ramseyInputs`](../papers/C4/source/verification.tex#L15) | [`Ramsey.ramseyInputs`](../formal/Ramsey/RamseyFormula.lean#L29-L32) | def |
| [`Core.subformulaSizes`](../papers/C4/source/verification.tex#L17) | [`Ramsey.Core.subformulaSizes`](../formal/Ramsey/Core/Values.lean#L17-L19) | def |
| [`Core.minimum_equiv`](../papers/C4/source/verification.tex#L18) | [`Ramsey.Core.minimum_equiv`](../formal/Ramsey/Core/Values.lean#L24-L50) | thm |
| [`Core.least_exists`](../papers/C4/source/verification.tex#L19) | [`Ramsey.Core.least_exists`](../formal/Ramsey/Core/Values.lean#L52-L60) | thm |
| [`Local.Tree`](../papers/C4/source/verification.tex#L22) | [`Ramsey.Local.Tree`](../formal/Ramsey/Local/Tree.lean#L20-L31) | ind |
| [`Local.ClauseTree`](../papers/C4/source/verification.tex#L23) | [`Ramsey.Local.ClauseTree`](../formal/Ramsey/Local/Simulate.lean#L22-L33) | ind |
| [`CellDag.result`](../papers/C4/source/verification.tex#L36) | [`Ramsey.CellDag.result`](../formal/Ramsey/CellDag/Result.lean#L19-L21) | paired proof |
| [`CellDag.rows_result`](../papers/C4/source/verification.tex#L38) | [`Ramsey.CellDag.rows_result`](../formal/Ramsey/CellDag/TypicalRows.lean#L18-L19) | paired proof |
| [`CellDag.single_result`](../papers/C4/source/verification.tex#L38) | [`Ramsey.CellDag.single_result`](../formal/Ramsey/CellDag/TypicalRows.lean#L15-L16) | paired proof |
| [`CellCommon.result`](../papers/C4/source/verification.tex#L39) | [`Ramsey.CellCommon.result`](../formal/Ramsey/CellCommon/Result.lean#L44-L46) | paired proof |
| [`CellBands.result`](../papers/C4/source/verification.tex#L41) | [`Ramsey.CellBands.result`](../formal/Ramsey/CellBands/Result.lean#L57-L59) | paired proof |
| [`CellRank.rank_bound`](../papers/C4/source/verification.tex#L43) | [`Ramsey.CellRank.rank_bound`](../formal/Ramsey/CellRank/Result.lean#L22-L25) | paired proof |
| [`CellRank.ratio`](../papers/C4/source/verification.tex#L43) | [`Ramsey.CellRank.ratio`](../formal/Ramsey/CellRank/Ratio.lean#L72-L75) | paired proof |
| [`CellRank.fractional`](../papers/C4/source/verification.tex#L44) | [`Ramsey.CellRank.fractional`](../formal/Ramsey/CellRank/Fractional.lean#L128-L131) | paired proof |
| [`CellBatch.result`](../papers/C4/source/verification.tex#L46) | [`Ramsey.CellBatch.result`](../formal/Ramsey/CellBatch/Result.lean#L30-L52) | paired proof |
| [`CellTerminal.result`](../papers/C4/source/verification.tex#L46) | [`Ramsey.CellTerminal.result`](../formal/Ramsey/CellTerminal/Result.lean#L75-L77) | paired proof |
| [`CellLens.result`](../papers/C4/source/verification.tex#L48) | [`Ramsey.CellLens.result`](../formal/Ramsey/CellLens/Result.lean#L26-L28) | paired proof |
| [`CellCover.result`](../papers/C4/source/verification.tex#L48) | [`Ramsey.CellCover.result`](../formal/Ramsey/CellCover/Result.lean#L34-L35) | paired proof |
| [`CellSelect.result`](../papers/C4/source/verification.tex#L50) | [`Ramsey.CellSelect.result`](../formal/Ramsey/CellSelect/Result.lean#L13-L25) | paired proof |
| [`CellPrice.result`](../papers/C4/source/verification.tex#L50) | [`Ramsey.CellPrice.result`](../formal/Ramsey/CellPrice/Result.lean#L38-L42) | paired proof |
| [`CellRank.exact_cover`](../papers/C4/source/verification.tex#L56) | [`Ramsey.CellRank.exact_cover`](../formal/Ramsey/CellRank/Fractional.lean#L120-L126) | thm |
| [`CellBasis.exact_partition`](../papers/C4/source/verification.tex#L59) | [`Ramsey.CellBasis.exact_partition`](../formal/Ramsey/CellBasis/Result.lean#L15-L21) | thm |
| [`CellBasis.Separates.pieces_le`](../papers/C4/source/verification.tex#L60) | [`Ramsey.CellBasis.Separates.pieces_le`](../formal/Ramsey/CellBasis/Optimal.lean#L70-L84) | thm |
| [`CellBatch.exact_line`](../papers/C4/source/verification.tex#L62) | [`Ramsey.CellBatch.exact_line`](../formal/Ramsey/CellBatch/Blocks.lean#L75-L93) | thm |
| [`CellBatch.block_rows`](../papers/C4/source/verification.tex#L63) | [`Ramsey.CellBatch.block_rows`](../formal/Ramsey/CellBatch/Merge.lean#L59-L77) | thm |
| [`CellTerminal.Entry`](../papers/C4/source/verification.tex#L65) | [`Ramsey.CellTerminal.Entry`](../formal/Ramsey/CellTerminal/Tests.lean#L51-L51) | def |
| [`CellTerminal.with_exact_budget`](../papers/C4/source/verification.tex#L66) | [`Ramsey.CellTerminal.with_exact_budget`](../formal/Ramsey/CellTerminal/Result.lean#L65-L73) | thm |
| [`CellDag.from_core`](../papers/C4/source/verification.tex#L75) | [`Ramsey.CellDag.from_core`](../formal/Ramsey/CellDag/Complete.lean#L34-L48) | thm |
| [`Mass.tight_typical`](../papers/C4/source/verification.tex#L76) | [`Ramsey.Mass.tight_typical`](../formal/Ramsey/Mass/Result.lean#L34-L48) | thm |
| [`CellTree.finite_result`](../papers/C4/source/verification.tex#L86) | [`Ramsey.CellTree.finite_result`](../formal/Ramsey/CellTree/Result.lean#L14-L15) | paired proof |
| [`CellTree.result`](../papers/C4/source/verification.tex#L86) | [`Ramsey.CellTree.result`](../formal/Ramsey/CellTree/Result.lean#L17-L18) | paired proof |
| [`CellBasis.result`](../papers/C4/source/verification.tex#L87) | [`Ramsey.CellBasis.result`](../formal/Ramsey/CellBasis/Result.lean#L27-L27) | paired proof |
| [`CellRate.result`](../papers/C4/source/verification.tex#L87) | [`Ramsey.CellRate.result`](../formal/Ramsey/CellRate/Result.lean#L50-L53) | paired proof |
| [`Window.solution`](../papers/C4/source/verification.tex#L94) | [`Ramsey.Window.solution`](../formal/Ramsey/Window/Solution.lean#L34-L38) | paired proof |
| [`Window.direct`](../papers/C4/source/verification.tex#L94) | [`Ramsey.Window.direct`](../formal/Ramsey/Window/Solution.lean#L105-L109) | paired proof |
| [`Near.Tradeoff.solution`](../papers/C4/source/verification.tex#L95) | [`Ramsey.Near.Tradeoff.solution`](../formal/Ramsey/Near/TradeSolution.lean#L57-L61) | paired proof |
| [`Local.Pieces.tree`](../papers/C4/source/verification.tex#L98) | [`Ramsey.Local.Pieces.tree`](../formal/Ramsey/Local/Search.lean#L132-L152) | thm |
| [`Near.tree`](../papers/C4/source/verification.tex#L99) | [`Ramsey.Near.tree`](../formal/Ramsey/Near/Tree.lean#L66-L68) | thm |
| [`Window.rich_bound`](../papers/C4/source/verification.tex#L100) | [`Ramsey.Window.rich_bound`](../formal/Ramsey/Window/Universal.lean#L70-L77) | thm |
| [`Window.estimates`](../papers/C4/source/verification.tex#L102) | [`Ramsey.Window.estimates`](../formal/Ramsey/Window/Parameters.lean#L405-L410) | paired proof |
| [`Prune.finite_result`](../papers/C4/source/verification.tex#L106) | [`Ramsey.Prune.finite_result`](../formal/Ramsey/Prune/Result.lean#L16-L16) | paired proof |
| [`PruneRandom.result`](../papers/C4/source/verification.tex#L108) | [`Ramsey.PruneRandom.result`](../formal/Ramsey/PruneRandom/Result.lean#L56-L69) | paired proof |
| [`PruneWeight.result`](../papers/C4/source/verification.tex#L108) | [`Ramsey.PruneWeight.result`](../formal/Ramsey/PruneWeight/Result.lean#L64-L66) | paired proof |
| [`Prune.Difficult`](../papers/C4/source/verification.tex#L109) | [`Ramsey.Prune.Difficult`](../formal/Ramsey/Prune/Goal.lean#L36-L38) | def |
| [`Prune.consequences`](../papers/C4/source/verification.tex#L111) | [`Ramsey.Prune.consequences`](../formal/Ramsey/Prune/Result.lean#L22-L24) | paired proof |
| [`Prune.result`](../papers/C4/source/verification.tex#L115) | [`Ramsey.Prune.result`](../formal/Ramsey/Prune/Result.lean#L18-L18) | paired proof |
| [`Prune.endpoint`](../papers/C4/source/verification.tex#L116) | [`Ramsey.Prune.endpoint`](../formal/Ramsey/Prune/Result.lean#L20-L20) | paired proof |

## C5

| In the paper | Lean declaration | Role |
| --- | --- | --- |
| [`Parity.ProductProof`](../papers/C5/source/verification.tex#L13) | [`Ramsey.Parity.ProductProof`](../formal/Ramsey/Products.lean#L22-L31) | ind |
| [`used`](../papers/C5/source/verification.tex#L14) | [`Ramsey.Parity.ProductProof.used`](../formal/Ramsey/Products.lean#L33-L34) | def |
| [`Critical.Raw`](../papers/C5/source/verification.tex#L19) | [`Ramsey.Critical.Raw`](../formal/Ramsey/Critical/Challenge.lean#L22-L24) | def |
| [`Critical.price`](../papers/C5/source/verification.tex#L21) | [`Ramsey.Critical.price`](../formal/Ramsey/Critical/Price.lean#L57-L72) | paired proof |
| [`Critical.short`](../papers/C5/source/verification.tex#L24) | [`Ramsey.Critical.short`](../formal/Ramsey/Critical/Cost.lean#L76-L81) | paired proof |
| [`Critical.sharp`](../papers/C5/source/verification.tex#L26) | [`Ramsey.Critical.sharp`](../formal/Ramsey/Critical/Star.lean#L162-L174) | paired proof |
| [`Critical.ramsey`](../papers/C5/source/verification.tex#L30) | [`Ramsey.Critical.ramsey`](../formal/Ramsey/Critical/Solution.lean#L78-L83) | paired proof |
| [`Core.ramsey_joint`](../papers/C5/source/verification.tex#L31) | [`Ramsey.Core.ramsey_joint`](../formal/Ramsey/Core/Joint.lean#L42-L54) | thm |
| [`Redundant.unit_cost`](../papers/C5/source/verification.tex#L33) | [`Ramsey.Redundant.unit_cost`](../formal/Ramsey/Redundant/Unit.lean#L40-L73) | paired proof |
| [`Redundant.binary_cost`](../papers/C5/source/verification.tex#L33) | [`Ramsey.Redundant.binary_cost`](../formal/Ramsey/Redundant/Solution.lean#L57-L69) | paired proof |
| [`Signed.graph`](../papers/C5/source/verification.tex#L37) | [`Ramsey.Signed.graph`](../formal/Ramsey/Signed/Goal.lean#L25-L30) | def |
| [`Excess.pattern`](../papers/C5/source/verification.tex#L40) | [`Ramsey.Excess.pattern`](../formal/Ramsey/Excess/Result.lean#L14-L14) | paired proof |
| [`Signed.exact_dimension`](../papers/C5/source/verification.tex#L47) | [`Ramsey.Signed.exact_dimension`](../formal/Ramsey/Signed/ExactResult.lean#L71-L71) | paired proof |
| [`Signed.minimum_exact`](../papers/C5/source/verification.tex#L49) | [`Ramsey.Signed.minimum_exact`](../formal/Ramsey/Signed/Question.lean#L183-L193) | thm |
| [`Matching.result`](../papers/C5/source/verification.tex#L52) | [`Ramsey.Matching.result`](../formal/Ramsey/Matching/Result.lean#L62-L66) | paired proof |
| [`Guards.guard`](../papers/C5/source/verification.tex#L61) | [`Ramsey.Guards.guard`](../formal/Ramsey/Guards/Guard.lean#L103-L105) | paired proof |
| [`Guards.Device.realize`](../papers/C5/source/verification.tex#L63) | [`Ramsey.Guards.Device.realize`](../formal/Ramsey/Guards/Goal.lean#L20-L20) | thm |
| [`Guards.Device.unique`](../papers/C5/source/verification.tex#L64) | [`Ramsey.Guards.Device.unique`](../formal/Ramsey/Guards/Many.lean#L12-L34) | thm |
| [`Guards.many`](../papers/C5/source/verification.tex#L65) | [`Ramsey.Guards.many`](../formal/Ramsey/Guards/Result.lean#L13-L13) | paired proof |
| [`Excess.result`](../papers/C5/source/verification.tex#L69) | [`Ramsey.Excess.result`](../formal/Ramsey/Excess/Result.lean#L16-L16) | paired proof |
| [`Signed.tests`](../papers/C5/source/verification.tex#L75) | [`Ramsey.Signed.tests`](../formal/Ramsey/Signed/Result.lean#L71-L73) | paired proof |
| [`Signed.sharp`](../papers/C5/source/verification.tex#L77) | [`Ramsey.Signed.sharp`](../formal/Ramsey/Signed/Result.lean#L81-L92) | paired proof |

## C5K

| In the paper | Lean declaration | Role |
| --- | --- | --- |
| [`CliqueCover.result`](../papers/C5K/source/verification.tex#L14) | [`Ramsey.CliqueCover.result`](../formal/Ramsey/CliqueCover/Result.lean#L22-L27) | paired proof |
| [`CliqueScale.packing`](../papers/C5K/source/verification.tex#L15) | [`Ramsey.CliqueScale.packing`](../formal/Ramsey/CliqueScale/Packing.lean#L47-L70) | paired proof |
| [`CliqueLift.result`](../papers/C5K/source/verification.tex#L16) | [`Ramsey.CliqueLift.result`](../formal/Ramsey/CliqueLift/Result.lean#L23-L25) | paired proof |
| [`CliqueScale.result`](../papers/C5K/source/verification.tex#L17) | [`Ramsey.CliqueScale.result`](../formal/Ramsey/CliqueScale/Result.lean#L15-L16) | paired proof |

## C5R

| In the paper | Lean declaration | Role |
| --- | --- | --- |
| [`Triangular.result`](../papers/C5R/source/exact.tex#L70) | [`Ramsey.Triangular.result`](../formal/Ramsey/Triangular/Result.lean#L15-L15) | paired proof |
| [`Triangular.Goal`](../papers/C5R/source/exact.tex#L71) | [`Ramsey.Triangular.Goal`](../formal/Ramsey/Triangular/Goal.lean#L21-L25) | paired goal |
| [`LayerRank.result`](../papers/C5R/source/exact.tex#L79) | [`Ramsey.LayerRank.result`](../formal/Ramsey/LayerRank/Result.lean#L24-L27) | paired proof |
| [`Exposure.result`](../papers/C5R/source/exact.tex#L81) | [`Ramsey.Exposure.result`](../formal/Ramsey/Exposure/Result.lean#L13-L21) | paired proof |
| [`ColourLoad.result`](../papers/C5R/source/exact.tex#L83) | [`Ramsey.ColourLoad.result`](../formal/Ramsey/ColourLoad/Result.lean#L76-L78) | paired proof |
| [`Triangular.assemble`](../papers/C5R/source/exact.tex#L85) | [`Ramsey.Triangular.assemble`](../formal/Ramsey/Triangular/Assemble.lean#L13-L39) | thm |
| [`Scale.single_valid`](../papers/C5R/source/exact.tex#L86) | [`Ramsey.Triangular.Scale.single_valid`](../formal/Ramsey/Triangular/One.lean#L55-L72) | thm |
| [`shieldPlan_valid`](../papers/C5R/source/exact.tex#L87) | [`Ramsey.Triangular.shieldPlan_valid`](../formal/Ramsey/Triangular/Multi.lean#L40-L58) | thm |
| [`Exposure.L`](../papers/C5R/source/exact.tex#L95) | [`Ramsey.Exposure.L`](../formal/Ramsey/Exposure/Projection.lean#L18-L18) | def |
| [`Exposure.discard`](../papers/C5R/source/exact.tex#L98) | [`Ramsey.Exposure.discard`](../formal/Ramsey/Exposure/Rules.lean#L19-L20) | def |

## C6

| In the paper | Lean declaration | Role |
| --- | --- | --- |
| [`pattern`](../papers/C6/source/verification.tex#L23) | [`Ramsey.AdaptiveCode.pattern`](../formal/Ramsey/AdaptiveCode/Pattern.lean#L67-L87) | paired proof |
| [`rank_patterns`](../papers/C6/source/verification.tex#L23) | [`Ramsey.AdaptiveCode.rank_patterns`](../formal/Ramsey/AdaptiveCode/RankPatterns.lean#L82-L89) | paired proof |
| [`mixed`](../papers/C6/source/verification.tex#L23) | [`Ramsey.AdaptiveCode.mixed`](../formal/Ramsey/AdaptiveCode/Mixed.lean#L193-L196) | paired proof |
| [`mixed_patterns_all`](../papers/C6/source/verification.tex#L24) | [`Ramsey.AdaptiveCode.mixed_patterns_all`](../formal/Ramsey/AdaptiveCode/MixedPatterns.lean#L27-L27) | paired proof |
| [`exchange`](../papers/C6/source/verification.tex#L26) | [`Ramsey.AdaptiveCode.exchange`](../formal/Ramsey/AdaptiveCode/Exchange.lean#L159-L175) | paired proof |
| [`scheme`](../papers/C6/source/verification.tex#L26) | [`Ramsey.AdaptiveCode.scheme`](../formal/Ramsey/AdaptiveCode/Scheme.lean#L112-L117) | paired proof |
| [`budget_ok`](../papers/C6/source/verification.tex#L26) | [`Ramsey.AdaptiveCode.budget_ok`](../formal/Ramsey/AdaptiveCode/Budget.lean#L118-L124) | paired proof |
| [`room`](../papers/C6/source/verification.tex#L27) | [`Ramsey.AdaptiveCode.room`](../formal/Ramsey/AdaptiveCode/Room.lean#L115-L115) | paired proof |
| [`uniform`](../papers/C6/source/verification.tex#L29) | [`Ramsey.AdaptiveCode.uniform`](../formal/Ramsey/AdaptiveCode/Uniform.lean#L71-L89) | paired proof |
| [`lists`](../papers/C6/source/verification.tex#L29) | [`Ramsey.AdaptiveCode.lists`](../formal/Ramsey/AdaptiveCode/Lists.lean#L176-L198) | paired proof |
| [`view`](../papers/C6/source/verification.tex#L29) | [`Ramsey.AdaptiveCode.view`](../formal/Ramsey/AdaptiveCode/View.lean#L69-L73) | paired proof |
| [`sieve`](../papers/C6/source/verification.tex#L31) | [`Ramsey.AdaptiveCode.sieve`](../formal/Ramsey/AdaptiveCode/Sieve.lean#L82-L86) | paired proof |
| [`transfer`](../papers/C6/source/verification.tex#L31) | [`Ramsey.AdaptiveCode.transfer`](../formal/Ramsey/AdaptiveCode/Transfer.lean#L60-L83) | paired proof |
| [`strength`](../papers/C6/source/verification.tex#L34) | [`Ramsey.AdaptiveCode.strength`](../formal/Ramsey/AdaptiveCode/Strength.lean#L82-L93) | paired proof |
| [`featureCount`](../papers/C6/source/verification.tex#L34) | [`Ramsey.AdaptiveCode.featureCount`](../formal/Ramsey/AdaptiveCode/FeatureCount.lean#L18-L33) | paired proof |
| [`featureRate`](../papers/C6/source/verification.tex#L34) | [`Ramsey.AdaptiveCode.featureRate`](../formal/Ramsey/AdaptiveCode/FeatureCount.lean#L123-L126) | paired proof |
| [`polynomial`](../papers/C6/source/verification.tex#L35) | [`Ramsey.AdaptiveCode.polynomial`](../formal/Ramsey/AdaptiveCode/Polynomial.lean#L112-L122) | paired proof |
| [`pcr`](../papers/C6/source/verification.tex#L35) | [`Ramsey.AdaptiveCode.pcr`](../formal/Ramsey/AdaptiveCode/Pcr.lean#L85-L87) | paired proof |
| [`weighted`](../papers/C6/source/verification.tex#L37) | [`Ramsey.AdaptiveCode.weighted`](../formal/Ramsey/AdaptiveCode/Weighted.lean#L400-L404) | paired proof |
| [`tensor_bound`](../papers/C6/source/verification.tex#L37) | [`Ramsey.AdaptiveCode.tensor_bound`](../formal/Ramsey/AdaptiveCode/Tensor.lean#L162-L182) | paired proof |
| [`window`](../papers/C6/source/verification.tex#L37) | [`Ramsey.AdaptiveCode.window`](../formal/Ramsey/AdaptiveCode/Window.lean#L83-L136) | paired proof |
| [`finite_sum`](../papers/C6/source/verification.tex#L40) | [`Ramsey.AdaptiveCode.finite_sum`](../formal/Ramsey/AdaptiveCode/FiniteSum.lean#L14-L41) | paired proof |
| [`sum_bound`](../papers/C6/source/verification.tex#L40) | [`Ramsey.AdaptiveCode.sum_bound`](../formal/Ramsey/AdaptiveCode/Sum.lean#L10-L10) | paired proof |
| [`equations`](../papers/C6/source/verification.tex#L40) | [`Ramsey.AdaptiveCode.equations`](../formal/Ramsey/AdaptiveCode/Equation.lean#L37-L37) | paired proof |
| [`Uniform`](../papers/C6/source/verification.tex#L45) | [`Ramsey.AdaptiveCode.Uniform`](../formal/Ramsey/AdaptiveCode/UniformGoal.lean#L32-L38) | def |
| [`View`](../papers/C6/source/verification.tex#L47) | [`Ramsey.AdaptiveCode.View`](../formal/Ramsey/AdaptiveCode/ViewGoal.lean#L29-L38) | def |
| [`Across`](../papers/C6/source/verification.tex#L50) | [`Ramsey.AdaptiveCode.Across`](../formal/Ramsey/AdaptiveCode/ViewGoal.lean#L43-L47) | def |
| [`Edit`](../papers/C6/source/verification.tex#L53) | [`Ramsey.AdaptiveCode.Edit`](../formal/Ramsey/AdaptiveCode/ViewGoal.lean#L23-L27) | def |
| [`Derive`](../papers/C6/source/verification.tex#L58) | [`Ramsey.AdaptiveCode.Derive`](../formal/Ramsey/AdaptiveCode/Proof.lean#L24-L30) | ind |
| [`HardOn`](../papers/C6/source/verification.tex#L60) | [`Ramsey.AdaptiveCode.HardOn`](../formal/Ramsey/AdaptiveCode/TransferGoal.lean#L18-L26) | def |
| [`Polynomial`](../papers/C6/source/verification.tex#L61) | [`Ramsey.AdaptiveCode.Polynomial`](../formal/Ramsey/AdaptiveCode/PolynomialGoal.lean#L16-L24) | ind |
| [`PcrBound`](../papers/C6/source/verification.tex#L63) | [`Ramsey.AdaptiveCode.PcrBound`](../formal/Ramsey/AdaptiveCode/StrengthGoal.lean#L36-L39) | def |
| [`SumDerivation`](../papers/C6/source/verification.tex#L65) | [`Ramsey.AdaptiveCode.SumDerivation`](../formal/Ramsey/AdaptiveCode/WeightedGoal.lean#L35-L44) | ind |
| [`Equations`](../papers/C6/source/verification.tex#L68) | [`Ramsey.AdaptiveCode.Equations`](../formal/Ramsey/AdaptiveCode/EquationGoal.lean#L14-L22) | ind |
| [`IndicatorProof`](../papers/C6/source/verification.tex#L69) | [`Ramsey.AdaptiveCode.IndicatorProof`](../formal/Ramsey/AdaptiveCode/EquationGoal.lean#L29-L37) | ind |
| [`Ramsey.detect_all`](../papers/C6/source/verification.tex#L74) | [`Ramsey.detect_all`](../formal/Ramsey/Detection.lean#L109-L121) | thm |
| [`Ramsey.descend`](../papers/C6/source/verification.tex#L74) | [`Ramsey.descend`](../formal/Ramsey/Descent.lean#L118-L147) | thm |
| [`Weighted.rank_pairing`](../papers/C6/source/verification.tex#L75) | [`Ramsey.AdaptiveCode.Weighted.rank_pairing`](../formal/Ramsey/AdaptiveCode/Weighted.lean#L107-L109) | thm |
| [`BinaryRamsey.Minimum.joint`](../papers/C6/source/verification.tex#L87) | [`BinaryRamsey.Minimum.joint`](../formal/Ramsey/MinimumSolution.lean#L94-L95) | paired proof |
| [`Ramsey.Encoding.joint`](../papers/C6/source/verification.tex#L91) | [`Ramsey.Encoding.joint`](../formal/Ramsey/Encoding/Result.lean#L63-L82) | thm |
| [`Ramsey.Sparse.lower`](../papers/C6/source/verification.tex#L92) | [`Ramsey.Sparse.lower`](../formal/Ramsey/Sparse/Bound.lean#L56-L68) | thm |
| [`Ramsey.Sparse.PCR.derives`](../papers/C6/source/verification.tex#L93) | [`Ramsey.Sparse.PCR.derives`](../formal/Ramsey/Sparse/Syntax.lean#L234-L235) | thm |
| [`BinaryRamsey.combined_both`](../papers/C6/source/verification.tex#L94) | [`BinaryRamsey.combined_both`](../formal/Ramsey/Sparse/Result.lean#L138-L167) | thm |
| [`Ramsey.norm_equation`](../papers/C6/source/verification.tex#L96) | [`Ramsey.norm_equation`](../formal/Ramsey/NormEquation.lean#L53-L69) | thm |
