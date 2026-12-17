# Theorem index

Open a proposition to read the exact assumptions, then follow its proof in the adjacent column. The [scope guide](../VERIFICATION.md) maps these profiles to the eight papers. The 286 rows contain 285 distinct pairs. The shared profile repeats one C1 pair.

[C1](#c1) · [C2](#c2) · [C3](#c3) · [C4](#c4) · [C5](#c5) · [C5K](#c5k) · [C5R](#c5r) · [C6](#c6) · [Shared](#shared)

## C1

Changing binary vertex names

### sensitivity

[Pairs](sensitivity/pairs.tsv) · [Recorded checks](sensitivity/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.TreeProfile.Goal`](../formal/Ramsey/TreeProfile/Goal.lean#L42-L44) | [`Ramsey.TreeProfile.result`](../formal/Ramsey/TreeProfile/Result.lean#L10-L11) |
| [`Ramsey.TreeProfile.UpperGoal`](../formal/Ramsey/TreeProfile/Goal.lean#L19-L24) | [`Ramsey.TreeUpper.result`](../formal/Ramsey/TreeUpper/Result.lean#L49-L52) |
| [`Ramsey.Capacity.Goal`](../formal/Ramsey/Capacity/Goal.lean#L19-L24) | [`Ramsey.Capacity.result`](../formal/Ramsey/Capacity/Result.lean#L21-L26) |
| [`Ramsey.Expansion.Goal`](../formal/Ramsey/Expansion/Goal.lean#L19-L26) | [`Ramsey.Expansion.result`](../formal/Ramsey/Expansion/Result.lean#L11-L12) |
| [`Ramsey.ExpansionGraph.Goal`](../formal/Ramsey/ExpansionGraph/Goal.lean#L23-L26) | [`Ramsey.ExpansionGraph.result`](../formal/Ramsey/ExpansionGraph/Result.lean#L80-L86) |
| [`Ramsey.Expansion.BoardGoal`](../formal/Ramsey/Expansion/BoardGoal.lean#L24-L30) | [`Ramsey.Expansion.board`](../formal/Ramsey/Expansion/Board.lean#L68-L77) |
| [`Ramsey.Palette.Maximum.Goal`](../formal/Ramsey/Palette/MaximumChallenge.lean#L58-L61) | [`Ramsey.Palette.Maximum.tradeoff`](../formal/Ramsey/Palette/MaximumSolution.lean#L84-L90) |

## C2

Ordered and list-restricted positions

### cliqueNext

[Pairs](cliqueNext/pairs.tsv) · [Recorded checks](cliqueNext/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.Unary.HalfGoal`](../formal/Ramsey/Unary/Targets.lean#L84-L93) | [`Ramsey.Unary.half`](../formal/Ramsey/Unary/Half.lean#L89-L115) |
| [`Ramsey.Unary.FixedGoal`](../formal/Ramsey/Unary/Targets.lean#L47-L52) | [`Ramsey.Unary.fixed`](../formal/Ramsey/Unary/Fixed.lean#L70-L74) |
| [`Ramsey.Unary.PlainGoal`](../formal/Ramsey/Unary/Targets.lean#L54-L57) | [`Ramsey.Unary.plain`](../formal/Ramsey/Unary/Fixed.lean#L76-L88) |
| [`Ramsey.Unary.SortedGoal`](../formal/Ramsey/Unary/Targets.lean#L59-L62) | [`Ramsey.Unary.sorted`](../formal/Ramsey/Unary/Ordered.lean#L38-L44) |
| [`Ramsey.Unary.RangeGoal`](../formal/Ramsey/Unary/Targets.lean#L72-L76) | [`Ramsey.Unary.plain_range`](../formal/Ramsey/Unary/Range.lean#L11-L19) |
| [`Ramsey.Unary.OrderedRangeGoal`](../formal/Ramsey/Unary/Targets.lean#L78-L82) | [`Ramsey.Unary.ordered_range`](../formal/Ramsey/Unary/Range.lean#L31-L45) |
| [`Ramsey.Unary.LinkGoal`](../formal/Ramsey/Unary/Challenge.lean#L14-L19) | [`Ramsey.Unary.link_theorem`](../formal/Ramsey/Unary/Local.lean#L12-L15) |
| [`Ramsey.Unary.HittingGoal`](../formal/Ramsey/Unary/Challenge.lean#L21-L27) | [`Ramsey.Unary.hitting`](../formal/Ramsey/Unary/Local.lean#L17-L19) |
| [`Ramsey.Unary.CountingGoal`](../formal/Ramsey/Unary/Challenge.lean#L29-L36) | [`Ramsey.Unary.counting`](../formal/Ramsey/Unary/Local.lean#L21-L23) |
| [`Ramsey.Unary.UpperGoal`](../formal/Ramsey/Unary/Existence.lean#L9-L16) | [`Ramsey.Unary.Small.upper`](../formal/Ramsey/Unary/Upper.lean#L181-L192) |
| [`Ramsey.Unary.Pairs.CliqueGoal`](../formal/Ramsey/Unary/Pairs.lean#L26-L31) | [`Ramsey.Unary.Pairs.covers`](../formal/Ramsey/Unary/Hits.lean#L111-L114) |
| [`Ramsey.Unary.Pairs.MomentGoal`](../formal/Ramsey/Unary/Pairs.lean#L33-L39) | [`Ramsey.Unary.Pairs.moment`](../formal/Ramsey/Unary/MomentBound.lean#L58-L78) |
| [`Ramsey.Unary.RobustGoal`](../formal/Ramsey/Unary/EditGoal.lean#L27-L33) | [`Ramsey.Unary.Pairs.robust`](../formal/Ramsey/Unary/Robust.lean#L52-L76) |
| [`Ramsey.Unary.RobustRangeGoal`](../formal/Ramsey/Unary/EditGoal.lean#L35-L39) | [`Ramsey.Unary.robust_range`](../formal/Ramsey/Unary/RobustOrder.lean#L54-L92) |
| [`Ramsey.Unary.SharpGoal`](../formal/Ramsey/Unary/SharpGoal.lean#L10-L20) | [`Ramsey.Unary.sharp`](../formal/Ramsey/Unary/Sharp.lean#L29-L48) |
| [`Ramsey.Unary.BlocksGoal`](../formal/Ramsey/Unary/BlocksGoal.lean#L15-L23) | [`Ramsey.Unary.blocks`](../formal/Ramsey/Unary/Blocks.lean#L33-L56) |
| [`Ramsey.Unary.AnyGoal`](../formal/Ramsey/Unary/AdditionsGoal.lean#L15-L21) | [`Ramsey.Unary.any_size`](../formal/Ramsey/Unary/Any.lean#L40-L71) |
| [`Ramsey.Unary.LevelGoal`](../formal/Ramsey/Unary/AdditionsGoal.lean#L23-L31) | [`Ramsey.Unary.Pairs.level`](../formal/Ramsey/Unary/Level.lean#L66-L81) |
| [`Ramsey.Unary.SmallCharGoal`](../formal/Ramsey/Unary/AdditionsGoal.lean#L43-L47) | [`Ramsey.Unary.Pairs.small_characteristic`](../formal/Ramsey/Unary/Congruence.lean#L40-L78) |
| [`Ramsey.Unary.OrderedHalfGoal`](../formal/Ramsey/Unary/AdditionsGoal.lean#L49-L56) | [`Ramsey.Unary.OrderRate.ordered_half`](../formal/Ramsey/Unary/OrderRate.lean#L65-L89) |
| [`Ramsey.Unary.VertexGoal`](../formal/Ramsey/Unary/EndpointGoal.lean#L13-L16) | [`Ramsey.Unary.vertex_iff`](../formal/Ramsey/Unary/Endpoints.lean#L13-L54) |
| [`Ramsey.Unary.CeilingGoal`](../formal/Ramsey/Unary/EndpointGoal.lean#L18-L21) | [`Ramsey.Unary.ceiling`](../formal/Ramsey/Unary/Endpoints.lean#L66-L69) |

### compiler

[Pairs](compiler/pairs.tsv) · [Recorded checks](compiler/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.Unary.CompilationGoal`](../formal/Ramsey/Unary/CompilationGoal.lean#L21-L26) | [`Ramsey.Unary.compile_proof`](../formal/Ramsey/Unary/Compilation.lean#L81-L90) |
| [`Ramsey.Unary.VertexTransferGoal`](../formal/Ramsey/Unary/CompilationGoal.lean#L12-L19) | [`Ramsey.Unary.compile_vertex`](../formal/Ramsey/Unary/Compilation.lean#L92-L94) |

### actual

[Pairs](actual/pairs.tsv) · [Recorded checks](actual/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.Unary.ActualListGoal`](../formal/Ramsey/Unary/ActualGoal.lean#L65-L69) | [`Ramsey.Unary.actual_list`](../formal/Ramsey/Unary/Actual.lean#L49-L52) |
| [`Ramsey.Unary.ActualVertexGoal`](../formal/Ramsey/Unary/ActualGoal.lean#L71-L75) | [`Ramsey.Unary.actual_vertex`](../formal/Ramsey/Unary/Actual.lean#L54-L63) |
| [`Ramsey.Unary.ActualEditGoal`](../formal/Ramsey/Unary/ActualGoal.lean#L78-L85) | [`Ramsey.Unary.actual_edit`](../formal/Ramsey/Unary/Actual.lean#L69-L88) |

## C3

Transversals and minimum subformulas

### lists

[Pairs](lists/pairs.tsv) · [Recorded checks](lists/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.Transversal.ClauseGoal`](../formal/Ramsey/Transversal/ClauseGoal.lean#L21-L24) | [`Ramsey.Transversal.small_families`](../formal/Ramsey/Transversal/Result.lean#L18-L18) |
| [`Ramsey.Transversal.TotalGoal`](../formal/Ramsey/Transversal/TotalGoal.lean#L53-L60) | [`Ramsey.Transversal.total`](../formal/Ramsey/Transversal/Result.lean#L16-L16) |
| [`Ramsey.Transversal.DenseGoal`](../formal/Ramsey/Transversal/DenseGoal.lean#L29-L33) | [`Ramsey.Transversal.dense`](../formal/Ramsey/Transversal/Lower.lean#L22-L23) |
| [`Ramsey.Transversal.UpperGoal`](../formal/Ramsey/Transversal/UpperGoal.lean#L64-L68) | [`Ramsey.Transversal.upper`](../formal/Ramsey/Transversal/Sharp.lean#L15-L15) |
| [`Ramsey.Transversal.AmbientDenseGoal`](../formal/Ramsey/Transversal/AmbientGoal.lean#L24-L29) | [`Ramsey.Transversal.ambient_dense`](../formal/Ramsey/Transversal/Wide.lean#L55-L58) |
| [`Ramsey.Transversal.AmbientUpperGoal`](../formal/Ramsey/Transversal/AmbientGoal.lean#L53-L61) | [`Ramsey.Transversal.ambient_upper`](../formal/Ramsey/Transversal/Sharp.lean#L17-L18) |
| [`Ramsey.Transversal.SamplingGoal`](../formal/Ramsey/Transversal/SamplingGoal.lean#L50-L57) | [`Ramsey.Transversal.sampling`](../formal/Ramsey/Transversal/Lower.lean#L19-L20) |
| [`Ramsey.Transversal.StepGoal`](../formal/Ramsey/Transversal/StepGoal.lean#L26-L43) | [`Ramsey.Transversal.one_step`](../formal/Ramsey/Transversal/Step.lean#L35-L60) |
| [`Ramsey.Transversal.ReserveGoal`](../formal/Ramsey/Transversal/ReserveGoal.lean#L21-L36) | [`Ramsey.Transversal.reserve_bound`](../formal/Ramsey/Transversal/Reserve.lean#L121-L140) |
| [`Ramsey.Transversal.CountGoal`](../formal/Ramsey/Transversal/CountGoal.lean#L24-L35) | [`Ramsey.Transversal.score_count`](../formal/Ramsey/Transversal/Count.lean#L131-L134) |
| [`Ramsey.Transversal.OrderGoal`](../formal/Ramsey/Transversal/OrderGoal.lean#L26-L33) | [`Ramsey.Transversal.order`](../formal/Ramsey/Transversal/Order.lean#L163-L170) |
| [`Ramsey.Transversal.FillGoal`](../formal/Ramsey/Transversal/FillGoal.lean#L33-L36) | [`Ramsey.Transversal.fill`](../formal/Ramsey/Transversal/Fill.lean#L237-L272) |
| [`Ramsey.Transversal.ReservoirGoal`](../formal/Ramsey/Transversal/ReservoirGoal.lean#L19-L23) | [`Ramsey.Transversal.reservoir_bound`](../formal/Ramsey/Transversal/Reservoir.lean#L147-L173) |
| [`Ramsey.Transversal.AsymptoticGoal`](../formal/Ramsey/Transversal/AsymptoticGoal.lean#L27-L31) | [`Ramsey.Transversal.asymptotic`](../formal/Ramsey/Transversal/Asymptotic.lean#L133-L139) |
| [`Ramsey.Transversal.TemplateGoal`](../formal/Ramsey/Transversal/UpperGoal.lean#L50-L55) | [`Ramsey.Transversal.template`](../formal/Ramsey/Transversal/Template.lean#L19-L45) |
| [`Ramsey.Transversal.MomentGoal`](../formal/Ramsey/Transversal/UpperGoal.lean#L34-L39) | [`Ramsey.Transversal.moment`](../formal/Ramsey/Transversal/Moment.lean#L253-L256) |
| [`Ramsey.Transversal.CostGoal`](../formal/Ramsey/Transversal/UpperGoal.lean#L41-L48) | [`Ramsey.Transversal.cost`](../formal/Ramsey/Transversal/Cost.lean#L266-L269) |
| [`Ramsey.Transversal.AmbientMomentGoal`](../formal/Ramsey/Transversal/AmbientGoal.lean#L37-L42) | [`Ramsey.Transversal.ambient_moment`](../formal/Ramsey/Transversal/Moment.lean#L236-L251) |
| [`Ramsey.Transversal.AmbientCostGoal`](../formal/Ramsey/Transversal/AmbientGoal.lean#L44-L51) | [`Ramsey.Transversal.ambient_cost`](../formal/Ramsey/Transversal/Cost.lean#L272-L278) |
| [`Ramsey.Transversal.PeelGoal`](../formal/Ramsey/Transversal/TotalGoal.lean#L21-L27) | [`Ramsey.Transversal.peel`](../formal/Ramsey/Transversal/Peel.lean#L61-L88) |
| [`Ramsey.Transversal.RoundGoal`](../formal/Ramsey/Transversal/TotalGoal.lean#L29-L37) | [`Ramsey.Transversal.round_lists`](../formal/Ramsey/Transversal/Round.lean#L254-L266) |
| [`Ramsey.Transversal.ScaleGoal`](../formal/Ramsey/Transversal/TotalGoal.lean#L47-L51) | [`Ramsey.Transversal.scales`](../formal/Ramsey/Transversal/Scales.lean#L49-L95) |

### totalCost

[Pairs](totalCost/pairs.tsv) · [Recorded checks](totalCost/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.ReserveJanson.MinimumGoal`](../formal/Ramsey/ReserveJanson/MinimumGoal.lean#L53-L55) | [`Ramsey.CoreMix.minimum`](../formal/Ramsey/CoreMix/Result.lean#L22-L22) |
| [`Ramsey.ReserveJanson.StabilityGoal`](../formal/Ramsey/ReserveJanson/StabilityGoal.lean#L60-L62) | [`Ramsey.CoreMix.stability`](../formal/Ramsey/CoreMix/Result.lean#L24-L24) |
| [`Ramsey.CoreTree.OptimalGoal`](../formal/Ramsey/CoreTree/Goal.lean#L68-L70) | [`Ramsey.CoreMix.optimal`](../formal/Ramsey/CoreMix/Optimal.lean#L13-L13) |
| [`Ramsey.ReserveJanson.ThinGoal`](../formal/Ramsey/ReserveJanson/ThinGoal.lean#L16-L19) | [`Ramsey.CoreMix.thin`](../formal/Ramsey/CoreMix/Result.lean#L18-L18) |
| [`Ramsey.ReserveJanson.LocalGoal`](../formal/Ramsey/ReserveJanson/LocalGoal.lean#L21-L24) | [`Ramsey.CoreMix.localized`](../formal/Ramsey/CoreMix/Result.lean#L20-L20) |
| [`Ramsey.CoreMix.TypicalGoal`](../formal/Ramsey/CoreMix/RegimeGoal.lean#L61-L66) | [`Ramsey.CoreMix.typical`](../formal/Ramsey/CoreMix/Result.lean#L16-L16) |
| [`Ramsey.CoreMix.ScaleGoal`](../formal/Ramsey/CoreMix/RegimeGoal.lean#L46-L46) | [`Ramsey.CoreRates.result`](../formal/Ramsey/CoreRates/Result.lean#L15-L16) |
| [`Ramsey.CoreMix.BalanceGoal`](../formal/Ramsey/CoreMix/BalanceGoal.lean#L21-L27) | [`Ramsey.CoreMix.balance`](../formal/Ramsey/CoreMix/Balance.lean#L59-L62) |
| [`Ramsey.CoreMix.JointGoal`](../formal/Ramsey/CoreMix/Goal.lean#L122-L126) | [`Ramsey.CoreMix.joint`](../formal/Ramsey/CoreMix/Finite.lean#L14-L14) |
| [`Ramsey.CoreMix.CombineGoal`](../formal/Ramsey/CoreMix/FrameGoal.lean#L69-L80) | [`Ramsey.CoreMix.combine`](../formal/Ramsey/CoreMix/Finite.lean#L16-L16) |
| [`Ramsey.CoreCost.OrderGoal`](../formal/Ramsey/CoreCost/Goal.lean#L33-L39) | [`Ramsey.CoreCost.order`](../formal/Ramsey/CoreCost/Order.lean#L45-L60) |
| [`Ramsey.CoreCost.CapacityGoal`](../formal/Ramsey/CoreCost/Goal.lean#L41-L50) | [`Ramsey.CoreCost.result`](../formal/Ramsey/CoreCost/Capacity.lean#L62-L64) |
| [`Ramsey.CoreCost.ForwardGoal`](../formal/Ramsey/CoreCost/Goal.lean#L52-L57) | [`Ramsey.CoreCost.forward`](../formal/Ramsey/CoreCost/Last.lean#L36-L53) |
| [`Ramsey.CoreCost.TangentGoal`](../formal/Ramsey/CoreCost/TangentGoal.lean#L20-L23) | [`Ramsey.CoreCost.balance`](../formal/Ramsey/CoreCost/Tangent.lean#L19-L27) |
| [`Ramsey.CoreCost.StabilityGoal`](../formal/Ramsey/CoreCost/TangentGoal.lean#L25-L30) | [`Ramsey.CoreCost.stability`](../formal/Ramsey/CoreCost/Tangent.lean#L52-L58) |
| [`Ramsey.CoreCost.PlanGoal`](../formal/Ramsey/CoreCost/TangentGoal.lean#L32-L42) | [`Ramsey.CoreCost.plan_bound`](../formal/Ramsey/CoreCost/Plan.lean#L35-L46) |
| [`Ramsey.CoreCost.SmallGoal`](../formal/Ramsey/CoreCost/ProjectionGoal.lean#L44-L53) | [`Ramsey.CoreCost.small`](../formal/Ramsey/CoreCost/Small.lean#L26-L38) |
| [`Ramsey.CoreCost.LargeGoal`](../formal/Ramsey/CoreCost/ProjectionGoal.lean#L55-L66) | [`Ramsey.CoreCost.large`](../formal/Ramsey/CoreCost/Large.lean#L44-L77) |
| [`Ramsey.CoreFlow.DataGoal`](../formal/Ramsey/CoreFlow/TailGoal.lean#L32-L39) | [`Ramsey.CoreFlow.data`](../formal/Ramsey/CoreFlow/Density.lean#L69-L76) |
| [`Ramsey.CoreFlow.TailGoal`](../formal/Ramsey/CoreFlow/TailGoal.lean#L19-L30) | [`Ramsey.CoreFlow.tail`](../formal/Ramsey/CoreFlow/Normal.lean#L71-L87) |
| [`Ramsey.CoreFlow.DrawGoal`](../formal/Ramsey/CoreFlow/DrawGoal.lean#L47-L58) | [`Ramsey.CoreFlow.draw`](../formal/Ramsey/CoreFlow/Draw.lean#L44-L62) |
| [`Ramsey.UniformMatrix.PredictionGoal`](../formal/Ramsey/UniformMatrix/WeightedGoal.lean#L62-L69) | [`Ramsey.UniformMatrix.prediction`](../formal/Ramsey/UniformMatrix/Prediction.lean#L80-L108) |
| [`Ramsey.UniformMatrix.AllGoal`](../formal/Ramsey/UniformMatrix/AllGoal.lean#L21-L25) | [`Ramsey.UniformMatrix.allResult`](../formal/Ramsey/UniformMatrix/Result.lean#L43-L61) |
| [`Ramsey.UniformMatrix.Goal`](../formal/Ramsey/UniformMatrix/Goal.lean#L22-L28) | [`Ramsey.UniformMatrix.result`](../formal/Ramsey/UniformMatrix/Result.lean#L63-L70) |
| [`Ramsey.UniformMatrix.WeightedGoal`](../formal/Ramsey/UniformMatrix/WeightedGoal.lean#L46-L49) | [`Ramsey.UniformMatrix.weightedResult`](../formal/Ramsey/UniformMatrix/Weighted.lean#L14-L24) |
| [`Ramsey.CoreLocal.CycleGoal`](../formal/Ramsey/CoreLocal/CycleGoal.lean#L44-L52) | [`Ramsey.CoreLocal.cycleBound`](../formal/Ramsey/CoreLocal/Cycles.lean#L18-L39) |
| [`Ramsey.CoreLocal.InducedGoal`](../formal/Ramsey/CoreLocal/CycleGoal.lean#L54-L66) | [`Ramsey.CoreLocal.induced`](../formal/Ramsey/CoreLocal/Cycles.lean#L41-L58) |
| [`Ramsey.CoreLocal.MixedGoal`](../formal/Ramsey/CoreLocal/FourGoal.lean#L28-L30) | [`Ramsey.CoreLocal.mixed`](../formal/Ramsey/CoreLocal/Four.lean#L23-L28) |
| [`Ramsey.CoreLocal.CutOfFourGoal`](../formal/Ramsey/CoreLocal/FourGoal.lean#L18-L21) | [`Ramsey.CoreLocal.cut_of_four`](../formal/Ramsey/CoreLocal/FourLower.lean#L55-L67) |
| [`Ramsey.CoreLocal.FourOfCutGoal`](../formal/Ramsey/CoreLocal/FourGoal.lean#L23-L26) | [`Ramsey.CoreLocal.four_of_cut`](../formal/Ramsey/CoreLocal/FourUpper.lean#L67-L81) |
| [`Ramsey.CoreLocal.MarginalGoal`](../formal/Ramsey/CoreLocal/Goal.lean#L40-L49) | [`Ramsey.CoreLocal.marginal`](../formal/Ramsey/CoreLocal/Iteration.lean#L100-L104) |
| [`Ramsey.CoreLocal.PreparedTrimGoal`](../formal/Ramsey/CoreLocal/TrimGoal.lean#L48-L66) | [`Ramsey.CoreLocal.preparedTrim`](../formal/Ramsey/CoreLocal/Prepared.lean#L76-L81) |
| [`Ramsey.CoreLocal.RowImprovementGoal`](../formal/Ramsey/CoreLocal/RowGoal.lean#L27-L31) | [`Ramsey.CoreLocal.rowImprovement`](../formal/Ramsey/CoreLocal/Rows.lean#L17-L34) |
| [`Ramsey.CoreLocal.RowStabilityGoal`](../formal/Ramsey/CoreLocal/RowGoal.lean#L33-L39) | [`Ramsey.CoreLocal.rowStability`](../formal/Ramsey/CoreLocal/Rows.lean#L36-L48) |
| [`Ramsey.CoreLocal.SignedGoal`](../formal/Ramsey/CoreLocal/Goal.lean#L51-L61) | [`Ramsey.CoreLocal.signed`](../formal/Ramsey/CoreLocal/Signed.lean#L60-L67) |
| [`Ramsey.CoreLocal.TrimGoal`](../formal/Ramsey/CoreLocal/TrimGoal.lean#L35-L46) | [`Ramsey.CoreLocal.trimResult`](../formal/Ramsey/CoreLocal/Trim.lean#L43-L64) |
| [`Ramsey.CoreDrawScale.Goal`](../formal/Ramsey/CoreDrawScale/Goal.lean#L23-L27) | [`Ramsey.CoreDrawScale.result`](../formal/Ramsey/CoreDrawScale/Result.lean#L31-L34) |
| [`Ramsey.CoreDrawScale.ToleranceGoal`](../formal/Ramsey/CoreDrawScale/Goal.lean#L17-L21) | [`Ramsey.CoreDrawScale.tolerance`](../formal/Ramsey/CoreDrawScale/Tolerance.lean#L84-L85) |
| [`Ramsey.CoreTailScale.Goal`](../formal/Ramsey/CoreTailScale/Goal.lean#L15-L23) | [`Ramsey.CoreTailScale.result`](../formal/Ramsey/CoreTailScale/Result.lean#L15-L21) |
| [`Ramsey.CoreSpaceScale.Goal`](../formal/Ramsey/CoreSpaceScale/Goal.lean#L14-L20) | [`Ramsey.CoreSpaceScale.result`](../formal/Ramsey/CoreSpaceScale/Result.lean#L15-L22) |
| [`Ramsey.CorePartition.GroupCollisionGoal`](../formal/Ramsey/CorePartition/CollisionGoal.lean#L21-L24) | [`Ramsey.CorePartition.group_collision`](../formal/Ramsey/CorePartition/Collision.lean#L26-L35) |
| [`Ramsey.CorePartition.CollisionGoal`](../formal/Ramsey/CorePartition/CollisionGoal.lean#L16-L19) | [`Ramsey.CorePartition.collision`](../formal/Ramsey/CorePartition/Collision.lean#L37-L41) |
| [`Ramsey.CorePartition.DominationGoal`](../formal/Ramsey/CorePartition/StableGoal.lean#L47-L51) | [`Ramsey.CorePartition.domination`](../formal/Ramsey/CorePartition/Domination.lean#L65-L72) |
| [`Ramsey.CorePartition.OutsideGoal`](../formal/Ramsey/CorePartition/FailureGoal.lean#L19-L22) | [`Ramsey.CorePartition.outside`](../formal/Ramsey/CorePartition/Failure.lean#L38-L47) |
| [`Ramsey.CorePartition.CapacityFailureGoal`](../formal/Ramsey/CorePartition/FailureGoal.lean#L24-L31) | [`Ramsey.CorePartition.capacity_failure`](../formal/Ramsey/CorePartition/Failure.lean#L49-L66) |
| [`Ramsey.CorePartition.GroupingGoal`](../formal/Ramsey/CorePartition/SelectionGoal.lean#L14-L17) | [`Ramsey.CorePartition.grouping`](../formal/Ramsey/CorePartition/Grouping.lean#L14-L45) |
| [`Ramsey.CorePartition.LocalizationGoal`](../formal/Ramsey/CorePartition/FailureGoal.lean#L33-L42) | [`Ramsey.CorePartition.localization`](../formal/Ramsey/CorePartition/Localization.lean#L47-L55) |
| [`Ramsey.CorePartition.PartitionGoal`](../formal/Ramsey/CorePartition/GraphGoal.lean#L42-L50) | [`Ramsey.CorePartition.partition`](../formal/Ramsey/CorePartition/Partition.lean#L56-L72) |
| [`Ramsey.CorePartition.RandomLawGoal`](../formal/Ramsey/CorePartition/DrawGoal.lean#L14-L24) | [`Ramsey.CorePartition.random_law`](../formal/Ramsey/CorePartition/RandomFour.lean#L38-L55) |
| [`Ramsey.CorePartition.RegularityGoal`](../formal/Ramsey/CorePartition/Goal.lean#L39-L48) | [`Ramsey.CorePartition.regularity`](../formal/Ramsey/CorePartition/Regularity.lean#L78-L85) |
| [`Ramsey.CorePartition.RepresentativesGoal`](../formal/Ramsey/CorePartition/RepGoal.lean#L54-L63) | [`Ramsey.CorePartition.representatives`](../formal/Ramsey/CorePartition/Representatives.lean#L52-L62) |
| [`Ramsey.CorePartition.SeedGoal`](../formal/Ramsey/CorePartition/SeedGoal.lean#L44-L59) | [`Ramsey.CorePartition.seed`](../formal/Ramsey/CorePartition/Seed.lean#L48-L72) |
| [`Ramsey.CorePartition.SelectionGoal`](../formal/Ramsey/CorePartition/SelectionGoal.lean#L19-L37) | [`Ramsey.CorePartition.selection`](../formal/Ramsey/CorePartition/Selection.lean#L14-L41) |
| [`Ramsey.CorePartition.StablePartitionGoal`](../formal/Ramsey/CorePartition/StableGoal.lean#L26-L35) | [`Ramsey.CorePartition.stable_partition`](../formal/Ramsey/CorePartition/Stable.lean#L33-L55) |
| [`Ramsey.CorePartition.StableUniformGoal`](../formal/Ramsey/CorePartition/StableGoal.lean#L37-L45) | [`Ramsey.CorePartition.stable_uniform`](../formal/Ramsey/CorePartition/Stable.lean#L57-L57) |
| [`Ramsey.CorePartition.StableBiasedGoal`](../formal/Ramsey/CorePartition/StableGoal.lean#L53-L61) | [`Ramsey.CorePartition.stable_biased`](../formal/Ramsey/CorePartition/Stable.lean#L59-L59) |
| [`Ramsey.CorePartition.StableRepresentativesGoal`](../formal/Ramsey/CorePartition/StableRepGoal.lean#L18-L27) | [`Ramsey.CorePartition.stable_representatives`](../formal/Ramsey/CorePartition/StableRepresentatives.lean#L15-L44) |
| [`Ramsey.CorePartition.UniformGoal`](../formal/Ramsey/CorePartition/GraphGoal.lean#L52-L58) | [`Ramsey.CorePartition.uniform`](../formal/Ramsey/CorePartition/Uniform.lean#L39-L52) |
| [`Ramsey.CoreCountScale.CountGoal`](../formal/Ramsey/CoreCountScale/Goal.lean#L15-L17) | [`Ramsey.CoreCountScale.count`](../formal/Ramsey/CoreCountScale/Count.lean#L52-L58) |
| [`Ramsey.ReserveJanson.JansonGoal`](../formal/Ramsey/ReserveJanson/Goal.lean#L37-L41) | [`Ramsey.ReserveJanson.janson`](../formal/Ramsey/ReserveJanson/Janson.lean#L106-L121) |
| [`Ramsey.ReserveJanson.ProjectionGoal`](../formal/Ramsey/ReserveJanson/Goal.lean#L50-L58) | [`Ramsey.ReserveJanson.projection_bound`](../formal/Ramsey/ReserveJanson/Projection.lean#L45-L64) |
| [`Ramsey.ReserveJanson.RecordsGoal`](../formal/Ramsey/ReserveJanson/Goal.lean#L64-L71) | [`Ramsey.ReserveJanson.result`](../formal/Ramsey/ReserveJanson/Result.lean#L13-L28) |
| [`Ramsey.ReserveJanson.DecayGoal`](../formal/Ramsey/ReserveJanson/Goal.lean#L73-L79) | [`Ramsey.ReserveJanson.decay`](../formal/Ramsey/ReserveJanson/Result.lean#L42-L55) |
| [`Ramsey.ReserveJanson.SharedGoal`](../formal/Ramsey/ReserveJanson/SpreadGoal.lean#L29-L35) | [`Ramsey.ReserveJanson.shared`](../formal/Ramsey/ReserveJanson/Shared.lean#L12-L39) |
| [`Ramsey.ReserveJanson.PairGoal`](../formal/Ramsey/ReserveJanson/SpreadGoal.lean#L53-L62) | [`Ramsey.ReserveJanson.pair`](../formal/Ramsey/ReserveJanson/Seeds.lean#L102-L113) |
| [`Ramsey.ReserveJanson.SpreadGoal`](../formal/Ramsey/ReserveJanson/SpreadGoal.lean#L88-L96) | [`Ramsey.ReserveJanson.spread`](../formal/Ramsey/ReserveJanson/Spread.lean#L74-L76) |
| [`Ramsey.ReserveJanson.EligibleGoal`](../formal/Ramsey/ReserveJanson/SpreadGoal.lean#L98-L107) | [`Ramsey.ReserveJanson.eligible`](../formal/Ramsey/ReserveJanson/Spread.lean#L78-L93) |
| [`Ramsey.ReserveJanson.StorageGoal`](../formal/Ramsey/ReserveJanson/StorageGoal.lean#L34-L40) | [`Ramsey.ReserveJanson.storage`](../formal/Ramsey/ReserveJanson/Storage.lean#L12-L48) |
| [`Ramsey.ReserveJanson.HeaderGoal`](../formal/Ramsey/ReserveJanson/StorageGoal.lean#L54-L58) | [`Ramsey.ReserveJanson.header`](../formal/Ramsey/ReserveJanson/Storage.lean#L73-L78) |
| [`Ramsey.ReserveJanson.BookGoal`](../formal/Ramsey/ReserveJanson/StorageGoal.lean#L70-L84) | [`Ramsey.ReserveJanson.book`](../formal/Ramsey/ReserveJanson/Book.lean#L33-L43) |
| [`Ramsey.ReserveJanson.GrowthGoal`](../formal/Ramsey/ReserveJanson/ScaleGoal.lean#L22-L30) | [`Ramsey.ReserveJanson.growth`](../formal/Ramsey/ReserveJanson/Growth.lean#L49-L73) |
| [`Ramsey.ReserveJanson.FadesGoal`](../formal/Ramsey/ReserveJanson/ScaleGoal.lean#L32-L37) | [`Ramsey.ReserveJanson.fades`](../formal/Ramsey/ReserveJanson/Fades.lean#L56-L69) |
| [`Ramsey.ReserveJanson.SimultaneousGoal`](../formal/Ramsey/ReserveJanson/ScaleGoal.lean#L39-L56) | [`Ramsey.ReserveJanson.simultaneous`](../formal/Ramsey/ReserveJanson/Simultaneous.lean#L13-L21) |
| [`Ramsey.ReserveJanson.ReadGoal`](../formal/Ramsey/ReserveJanson/CoverGoal.lean#L83-L90) | [`Ramsey.ReserveJanson.read`](../formal/Ramsey/ReserveJanson/Read.lean#L65-L67) |
| [`Ramsey.ReserveJanson.ReverseGoal`](../formal/Ramsey/ReserveJanson/CoverGoal.lean#L92-L104) | [`Ramsey.ReserveJanson.reverse`](../formal/Ramsey/ReserveJanson/Reverse.lean#L61-L67) |
| [`Ramsey.ReserveJanson.GraphFiniteGoal`](../formal/Ramsey/ReserveJanson/CoverGoal.lean#L106-L112) | [`Ramsey.ReserveJanson.graph_finite`](../formal/Ramsey/ReserveJanson/Reverse.lean#L69-L75) |
| [`Ramsey.ReserveJanson.GraphGoal`](../formal/Ramsey/ReserveJanson/CoverGoal.lean#L114-L120) | [`Ramsey.ReserveJanson.graph`](../formal/Ramsey/ReserveJanson/Graph.lean#L28-L42) |
| [`Ramsey.ReserveJanson.SimpleGoal`](../formal/Ramsey/ReserveJanson/CoverGoal.lean#L122-L129) | [`Ramsey.ReserveJanson.simple_graph`](../formal/Ramsey/ReserveJanson/Graph.lean#L44-L53) |
| [`Ramsey.ReserveJanson.CylinderGoal`](../formal/Ramsey/ReserveJanson/BridgeGoal.lean#L13-L15) | [`Ramsey.ReserveJanson.projection_id`](../formal/Ramsey/ReserveJanson/Bridge.lean#L12-L18) |
| [`Ramsey.ReserveJanson.MassGoal`](../formal/Ramsey/ReserveJanson/BridgeGoal.lean#L17-L20) | [`Ramsey.ReserveJanson.edges_mass`](../formal/Ramsey/ReserveJanson/Bridge.lean#L27-L44) |
| [`Ramsey.ReserveJanson.PowEdgesGoal`](../formal/Ramsey/ReserveJanson/BridgeGoal.lean#L22-L26) | [`Ramsey.ReserveJanson.pow_edges`](../formal/Ramsey/ReserveJanson/Bridge.lean#L46-L48) |
| [`Ramsey.ReserveJanson.ChooseGoal`](../formal/Ramsey/ReserveJanson/BridgeGoal.lean#L28-L29) | [`Ramsey.ReserveJanson.pow_choose`](../formal/Ramsey/ReserveJanson/Bridge.lean#L50-L52) |
| [`Ramsey.ReserveJanson.NormalizeGoal`](../formal/Ramsey/ReserveJanson/BridgeGoal.lean#L31-L39) | [`Ramsey.ReserveJanson.normalize`](../formal/Ramsey/ReserveJanson/Bridge.lean#L54-L78) |
| [`Ramsey.ReserveJanson.BucketGoal`](../formal/Ramsey/ReserveJanson/BucketGoal.lean#L29-L33) | [`Ramsey.ReserveJanson.bucket`](../formal/Ramsey/ReserveJanson/Bucket.lean#L89-L94) |
| [`Ramsey.ReserveJanson.BucketSizeGoal`](../formal/Ramsey/ReserveJanson/BucketGoal.lean#L35-L37) | [`Ramsey.ReserveJanson.bucket_size`](../formal/Ramsey/ReserveJanson/Sparse.lean#L12-L26) |
| [`Ramsey.ReserveJanson.SparseGoal`](../formal/Ramsey/ReserveJanson/BucketGoal.lean#L39-L45) | [`Ramsey.ReserveJanson.sparse`](../formal/Ramsey/ReserveJanson/Sparse.lean#L36-L48) |
| [`Ramsey.ReserveJanson.RelabelGoal`](../formal/Ramsey/ReserveJanson/MinimumGoal.lean#L19-L22) | [`Ramsey.ReserveJanson.relabel`](../formal/Ramsey/ReserveJanson/Index.lean#L61-L68) |
| [`Ramsey.ReserveJanson.IndexLowerGoal`](../formal/Ramsey/ReserveJanson/MinimumGoal.lean#L24-L27) | [`Ramsey.ReserveJanson.index_lower`](../formal/Ramsey/ReserveJanson/Selectors.lean#L59-L64) |
| [`Ramsey.ReserveJanson.IndexUpperGoal`](../formal/Ramsey/ReserveJanson/MinimumGoal.lean#L29-L31) | [`Ramsey.ReserveJanson.index_upper`](../formal/Ramsey/ReserveJanson/FirstPositions.lean#L59-L62) |
| [`Ramsey.ReserveJanson.UnorderedGoal`](../formal/Ramsey/ReserveJanson/MinimumGoal.lean#L33-L36) | [`Ramsey.ReserveJanson.unordered`](../formal/Ramsey/ReserveJanson/Unordered.lean#L34-L45) |
| [`Ramsey.ReserveJanson.PrefixGoal`](../formal/Ramsey/ReserveJanson/MinimumGoal.lean#L38-L40) | [`Ramsey.ReserveJanson.prefix_bound`](../formal/Ramsey/ReserveJanson/Prefix.lean#L38-L44) |
| [`Ramsey.ReserveJanson.OptimumGoal`](../formal/Ramsey/ReserveJanson/MinimumGoal.lean#L49-L51) | [`Ramsey.ReserveJanson.optimum`](../formal/Ramsey/ReserveJanson/Optimum.lean#L47-L59) |
| [`Ramsey.ReserveJanson.RatesGoal`](../formal/Ramsey/ReserveJanson/RatesGoal.lean#L24-L29) | [`Ramsey.ReserveJanson.rates`](../formal/Ramsey/ReserveJanson/Rates.lean#L71-L81) |
| [`Ramsey.ReserveJanson.VarianceGoal`](../formal/Ramsey/ReserveJanson/RatesGoal.lean#L31-L38) | [`Ramsey.ReserveJanson.variance`](../formal/Ramsey/ReserveJanson/Variance.lean#L64-L84) |
| [`Ramsey.ReserveJanson.ApproxGoal`](../formal/Ramsey/ReserveJanson/RatesGoal.lean#L40-L44) | [`Ramsey.ReserveJanson.approx`](../formal/Ramsey/ReserveJanson/Approx.lean#L56-L69) |
| [`Ramsey.ReserveJanson.RatesLimitGoal`](../formal/Ramsey/ReserveJanson/RatesGoal.lean#L46-L51) | [`Ramsey.ReserveJanson.rates_limit`](../formal/Ramsey/ReserveJanson/Approx.lean#L71-L95) |
| [`Ramsey.ReserveJanson.BalanceGoal`](../formal/Ramsey/ReserveJanson/StabilityGoal.lean#L33-L35) | [`Ramsey.ReserveJanson.balance`](../formal/Ramsey/ReserveJanson/Balance.lean#L48-L65) |
| [`Ramsey.CoreTree.FiniteGoal`](../formal/Ramsey/CoreTree/Goal.lean#L39-L41) | [`Ramsey.CoreTree.finite`](../formal/Ramsey/CoreTree/Finite.lean#L40-L47) |
| [`Ramsey.CoreTree.LowerGoal`](../formal/Ramsey/CoreTree/Goal.lean#L43-L44) | [`Ramsey.CoreTree.lower`](../formal/Ramsey/CoreTree/Lower.lean#L14-L25) |
| [`Ramsey.CoreTree.UpperGoal`](../formal/Ramsey/CoreTree/Goal.lean#L50-L52) | [`Ramsey.CoreTree.result`](../formal/Ramsey/CoreTree/Upper.lean#L31-L47) |
| [`Ramsey.CoreTree.SuccessGoal`](../formal/Ramsey/CoreTree/Goal.lean#L54-L55) | [`Ramsey.CoreTree.success`](../formal/Ramsey/CoreTree/Upper.lean#L60-L69) |

## C4

Shared proofs, trees and local degree

### cellDag

[Pairs](cellDag/pairs.tsv) · [Recorded checks](cellDag/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.CellDag.Goal`](../formal/Ramsey/CellDag/Goal.lean#L27-L30) | [`Ramsey.CellDag.result`](../formal/Ramsey/CellDag/Result.lean#L19-L21) |
| [`Ramsey.CellDag.RowsGoal`](../formal/Ramsey/CellDag/Demand.lean#L36-L40) | [`Ramsey.CellDag.rows_result`](../formal/Ramsey/CellDag/TypicalRows.lean#L18-L19) |
| [`Ramsey.CellDag.SingleGoal`](../formal/Ramsey/CellDag/RandomGoal.lean#L24-L27) | [`Ramsey.CellDag.single_result`](../formal/Ramsey/CellDag/TypicalRows.lean#L15-L16) |
| [`Ramsey.CellDag.CommonGoal`](../formal/Ramsey/CellDag/RandomGoal.lean#L18-L22) | [`Ramsey.CellCommon.result`](../formal/Ramsey/CellCommon/Result.lean#L44-L46) |
| [`Ramsey.CellDag.BandsGoal`](../formal/Ramsey/CellDag/Bands.lean#L29-L29) | [`Ramsey.CellBands.result`](../formal/Ramsey/CellBands/Result.lean#L57-L59) |
| [`Ramsey.CellDag.RankGoal`](../formal/Ramsey/CellDag/RankGoal.lean#L28-L30) | [`Ramsey.CellRank.rank_bound`](../formal/Ramsey/CellRank/Result.lean#L22-L25) |
| [`Ramsey.CellDag.RatioGoal`](../formal/Ramsey/CellDag/RankGoal.lean#L32-L34) | [`Ramsey.CellRank.ratio`](../formal/Ramsey/CellRank/Ratio.lean#L72-L75) |
| [`Ramsey.CellDag.FractionalGoal`](../formal/Ramsey/CellDag/RankGoal.lean#L23-L26) | [`Ramsey.CellRank.fractional`](../formal/Ramsey/CellRank/Fractional.lean#L128-L131) |
| [`Ramsey.CellDag.LensGoal`](../formal/Ramsey/CellDag/Lens.lean#L21-L26) | [`Ramsey.CellLens.result`](../formal/Ramsey/CellLens/Result.lean#L26-L28) |
| [`Ramsey.CellDag.CoverGoal`](../formal/Ramsey/CellDag/Cover.lean#L21-L21) | [`Ramsey.CellCover.result`](../formal/Ramsey/CellCover/Result.lean#L34-L35) |
| [`Ramsey.CellDag.PriceGoal`](../formal/Ramsey/CellDag/Price.lean#L24-L25) | [`Ramsey.CellPrice.result`](../formal/Ramsey/CellPrice/Result.lean#L38-L42) |
| [`Ramsey.CellDag.BatchGoal`](../formal/Ramsey/CellDag/BatchGoal.lean#L30-L34) | [`Ramsey.CellBatch.result`](../formal/Ramsey/CellBatch/Result.lean#L30-L52) |
| [`Ramsey.CellDag.TerminalGoal`](../formal/Ramsey/CellDag/GridGoal.lean#L24-L32) | [`Ramsey.CellTerminal.result`](../formal/Ramsey/CellTerminal/Result.lean#L75-L77) |
| [`Ramsey.CellDag.SelectionGoal`](../formal/Ramsey/CellDag/SelectGoal.lean#L14-L22) | [`Ramsey.CellSelect.result`](../formal/Ramsey/CellSelect/Result.lean#L13-L25) |

### cellTree

[Pairs](cellTree/pairs.tsv) · [Recorded checks](cellTree/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.CellTree.Goal`](../formal/Ramsey/CellTree/Goal.lean#L25-L28) | [`Ramsey.CellTree.result`](../formal/Ramsey/CellTree/Result.lean#L17-L18) |
| [`Ramsey.CellTree.FiniteGoal`](../formal/Ramsey/CellTree/Goal.lean#L20-L23) | [`Ramsey.CellTree.finite_result`](../formal/Ramsey/CellTree/Result.lean#L14-L15) |
| [`Ramsey.CellTree.CellGoal`](../formal/Ramsey/CellTree/CellGoal.lean#L23-L23) | [`Ramsey.CellBasis.result`](../formal/Ramsey/CellBasis/Result.lean#L27-L27) |
| [`Ramsey.CellTree.VolumeGoal`](../formal/Ramsey/CellTree/CellGoal.lean#L25-L28) | [`Ramsey.CellRate.result`](../formal/Ramsey/CellRate/Result.lean#L50-L53) |

### prune

[Pairs](prune/pairs.tsv) · [Recorded checks](prune/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.Prune.Goal`](../formal/Ramsey/Prune/Goal.lean#L53-L56) | [`Ramsey.Prune.result`](../formal/Ramsey/Prune/Result.lean#L18-L18) |
| [`Ramsey.Prune.FiniteGoal`](../formal/Ramsey/Prune/Goal.lean#L50-L51) | [`Ramsey.Prune.finite_result`](../formal/Ramsey/Prune/Result.lean#L16-L16) |
| [`Ramsey.Prune.EndpointGoal`](../formal/Ramsey/Prune/EndpointGoal.lean#L15-L19) | [`Ramsey.Prune.endpoint`](../formal/Ramsey/Prune/Result.lean#L20-L20) |
| [`Ramsey.Prune.ConsequencesGoal`](../formal/Ramsey/Prune/EndpointGoal.lean#L21-L32) | [`Ramsey.Prune.consequences`](../formal/Ramsey/Prune/Result.lean#L22-L24) |
| [`Ramsey.Prune.WeightGoal`](../formal/Ramsey/Prune/Weights.lean#L41-L43) | [`Ramsey.PruneWeight.result`](../formal/Ramsey/PruneWeight/Result.lean#L64-L66) |
| [`Ramsey.Prune.UniformGoal`](../formal/Ramsey/Prune/Random.lean#L20-L23) | [`Ramsey.PruneRandom.result`](../formal/Ramsey/PruneRandom/Result.lean#L56-L69) |

## C5

Strict inputs and detection

### charge

[Pairs](charge/pairs.tsv) · [Recorded checks](charge/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.Excess.Goal`](../formal/Ramsey/Excess/Goal.lean#L23-L25) | [`Ramsey.Excess.result`](../formal/Ramsey/Excess/Result.lean#L16-L16) |
| [`Ramsey.Excess.PatternGoal`](../formal/Ramsey/Excess/PatternGoal.lean#L26-L30) | [`Ramsey.Excess.pattern`](../formal/Ramsey/Excess/Result.lean#L14-L14) |
| [`Ramsey.Guards.GuardGoal`](../formal/Ramsey/Guards/Goal.lean#L23-L24) | [`Ramsey.Guards.guard`](../formal/Ramsey/Guards/Guard.lean#L103-L105) |
| [`Ramsey.Guards.ManyGoal`](../formal/Ramsey/Guards/Goal.lean#L26-L31) | [`Ramsey.Guards.many`](../formal/Ramsey/Guards/Result.lean#L13-L13) |
| [`Ramsey.Signed.TestsGoal`](../formal/Ramsey/Signed/Goal.lean#L49-L51) | [`Ramsey.Signed.tests`](../formal/Ramsey/Signed/Result.lean#L71-L73) |
| [`Ramsey.Signed.SharpGoal`](../formal/Ramsey/Signed/Goal.lean#L53-L57) | [`Ramsey.Signed.sharp`](../formal/Ramsey/Signed/Result.lean#L81-L92) |
| [`Ramsey.Signed.ExactGoal`](../formal/Ramsey/Signed/MatchGoal.lean#L35-L37) | [`Ramsey.Signed.exact_dimension`](../formal/Ramsey/Signed/ExactResult.lean#L71-L71) |
| [`Ramsey.Signed.MatchGoal`](../formal/Ramsey/Signed/MatchGoal.lean#L28-L30) | [`Ramsey.Matching.result`](../formal/Ramsey/Matching/Result.lean#L62-L66) |

## C5K

Many colors and fixed clique sizes

### paletteLift

[Pairs](paletteLift/pairs.tsv) · [Recorded checks](paletteLift/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.CliqueScale.Goal`](../formal/Ramsey/CliqueScale/Goal.lean#L17-L20) | [`Ramsey.CliqueScale.result`](../formal/Ramsey/CliqueScale/Result.lean#L15-L16) |
| [`Ramsey.CliqueLift.LiftGoal`](../formal/Ramsey/CliqueLift/Goal.lean#L53-L57) | [`Ramsey.CliqueLift.result`](../formal/Ramsey/CliqueLift/Result.lean#L23-L25) |
| [`Ramsey.CliqueCover.Goal`](../formal/Ramsey/CliqueCover/Goal.lean#L9-L12) | [`Ramsey.CliqueCover.result`](../formal/Ramsey/CliqueCover/Result.lean#L22-L27) |
| [`Ramsey.CliqueScale.PackingGoal`](../formal/Ramsey/CliqueScale/PackingGoal.lean#L12-L16) | [`Ramsey.CliqueScale.packing`](../formal/Ramsey/CliqueScale/Packing.lean#L47-L70) |

## C5R

A uniform multicolor bound

### multicolourClean

[Pairs](multicolourClean/pairs.tsv) · [Recorded checks](multicolourClean/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.Triangular.Goal`](../formal/Ramsey/Triangular/Goal.lean#L21-L25) | [`Ramsey.Triangular.result`](../formal/Ramsey/Triangular/Result.lean#L15-L15) |
| [`Ramsey.Triangular.RankGoal`](../formal/Ramsey/Triangular/RankGoal.lean#L41-L42) | [`Ramsey.LayerRank.result`](../formal/Ramsey/LayerRank/Result.lean#L24-L27) |
| [`Ramsey.Triangular.LoadGoal`](../formal/Ramsey/Triangular/LoadGoal.lean#L56-L58) | [`Ramsey.ColourLoad.result`](../formal/Ramsey/ColourLoad/Result.lean#L76-L78) |
| [`Ramsey.Triangular.WitnessGoal`](../formal/Ramsey/Triangular/WitnessGoal.lean#L34-L38) | [`Ramsey.Exposure.result`](../formal/Ramsey/Exposure/Result.lean#L13-L21) |

## C6

Graph-dependent encodings

### filters

[Pairs](filters/pairs.tsv) · [Recorded checks](filters/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.AdaptiveCode.StrengthGoal`](../formal/Ramsey/AdaptiveCode/StrengthGoal.lean#L41-L47) | [`Ramsey.AdaptiveCode.strength`](../formal/Ramsey/AdaptiveCode/Strength.lean#L82-L93) |
| [`Ramsey.AdaptiveCode.EquationGoal`](../formal/Ramsey/AdaptiveCode/EquationGoal.lean#L39-L49) | [`Ramsey.AdaptiveCode.equations`](../formal/Ramsey/AdaptiveCode/Equation.lean#L37-L37) |
| [`Ramsey.AdaptiveCode.SumGoal`](../formal/Ramsey/AdaptiveCode/SumGoal.lean#L31-L36) | [`Ramsey.AdaptiveCode.sum_bound`](../formal/Ramsey/AdaptiveCode/Sum.lean#L10-L10) |
| [`Ramsey.AdaptiveCode.FiniteSumGoal`](../formal/Ramsey/AdaptiveCode/SumGoal.lean#L21-L29) | [`Ramsey.AdaptiveCode.finite_sum`](../formal/Ramsey/AdaptiveCode/FiniteSum.lean#L14-L41) |
| [`Ramsey.AdaptiveCode.ViewGoal`](../formal/Ramsey/AdaptiveCode/ViewGoal.lean#L49-L54) | [`Ramsey.AdaptiveCode.view`](../formal/Ramsey/AdaptiveCode/View.lean#L69-L73) |
| [`Ramsey.AdaptiveCode.TransferGoal`](../formal/Ramsey/AdaptiveCode/TransferGoal.lean#L28-L34) | [`Ramsey.AdaptiveCode.transfer`](../formal/Ramsey/AdaptiveCode/Transfer.lean#L60-L83) |
| [`Ramsey.AdaptiveCode.UniformGoal`](../formal/Ramsey/AdaptiveCode/UniformGoal.lean#L40-L43) | [`Ramsey.AdaptiveCode.uniform`](../formal/Ramsey/AdaptiveCode/Uniform.lean#L71-L89) |
| [`Ramsey.AdaptiveCode.RankGoal`](../formal/Ramsey/AdaptiveCode/RankGoal.lean#L20-L28) | [`Ramsey.AdaptiveCode.rank_patterns`](../formal/Ramsey/AdaptiveCode/RankPatterns.lean#L82-L89) |
| [`Ramsey.AdaptiveCode.PatternGoal`](../formal/Ramsey/AdaptiveCode/CompressionGoal.lean#L17-L20) | [`Ramsey.AdaptiveCode.pattern`](../formal/Ramsey/AdaptiveCode/Pattern.lean#L67-L87) |
| [`Ramsey.AdaptiveCode.MixedGoal`](../formal/Ramsey/AdaptiveCode/MixedGoal.lean#L41-L51) | [`Ramsey.AdaptiveCode.mixed`](../formal/Ramsey/AdaptiveCode/Mixed.lean#L193-L196) |
| [`Ramsey.AdaptiveCode.MixedPatternsGoal`](../formal/Ramsey/AdaptiveCode/MixedPatternsGoal.lean#L9-L21) | [`Ramsey.AdaptiveCode.mixed_patterns_all`](../formal/Ramsey/AdaptiveCode/MixedPatterns.lean#L27-L27) |
| [`Ramsey.AdaptiveCode.ExchangeGoal`](../formal/Ramsey/AdaptiveCode/CompressionGoal.lean#L29-L34) | [`Ramsey.AdaptiveCode.exchange`](../formal/Ramsey/AdaptiveCode/Exchange.lean#L159-L175) |
| [`Ramsey.AdaptiveCode.SchemeGoal`](../formal/Ramsey/AdaptiveCode/SchemeGoal.lean#L30-L43) | [`Ramsey.AdaptiveCode.scheme`](../formal/Ramsey/AdaptiveCode/Scheme.lean#L112-L117) |
| [`Ramsey.AdaptiveCode.BudgetGoal`](../formal/Ramsey/AdaptiveCode/BudgetGoal.lean#L9-L22) | [`Ramsey.AdaptiveCode.budget_ok`](../formal/Ramsey/AdaptiveCode/Budget.lean#L118-L124) |
| [`Ramsey.AdaptiveCode.ListsGoal`](../formal/Ramsey/AdaptiveCode/ListsGoal.lean#L11-L22) | [`Ramsey.AdaptiveCode.lists`](../formal/Ramsey/AdaptiveCode/Lists.lean#L176-L198) |
| [`Ramsey.AdaptiveCode.RoomGoal`](../formal/Ramsey/AdaptiveCode/RoomGoal.lean#L39-L40) | [`Ramsey.AdaptiveCode.room`](../formal/Ramsey/AdaptiveCode/Room.lean#L115-L115) |
| [`Ramsey.AdaptiveCode.SieveGoal`](../formal/Ramsey/AdaptiveCode/SieveGoal.lean#L20-L28) | [`Ramsey.AdaptiveCode.sieve`](../formal/Ramsey/AdaptiveCode/Sieve.lean#L82-L86) |
| [`Ramsey.AdaptiveCode.FeatureCountGoal`](../formal/Ramsey/AdaptiveCode/FeatureCountGoal.lean#L23-L25) | [`Ramsey.AdaptiveCode.featureCount`](../formal/Ramsey/AdaptiveCode/FeatureCount.lean#L18-L33) |
| [`Ramsey.AdaptiveCode.FeatureRateGoal`](../formal/Ramsey/AdaptiveCode/FeatureCountGoal.lean#L27-L31) | [`Ramsey.AdaptiveCode.featureRate`](../formal/Ramsey/AdaptiveCode/FeatureCount.lean#L123-L126) |
| [`Ramsey.AdaptiveCode.PolynomialGoal`](../formal/Ramsey/AdaptiveCode/PolynomialGoal.lean#L26-L30) | [`Ramsey.AdaptiveCode.polynomial`](../formal/Ramsey/AdaptiveCode/Polynomial.lean#L112-L122) |
| [`Ramsey.AdaptiveCode.PcrGoal`](../formal/Ramsey/AdaptiveCode/PcrGoal.lean#L43-L47) | [`Ramsey.AdaptiveCode.pcr`](../formal/Ramsey/AdaptiveCode/Pcr.lean#L85-L87) |
| [`Ramsey.AdaptiveCode.WeightedGoal`](../formal/Ramsey/AdaptiveCode/WeightedGoal.lean#L46-L54) | [`Ramsey.AdaptiveCode.weighted`](../formal/Ramsey/AdaptiveCode/Weighted.lean#L400-L404) |
| [`Ramsey.AdaptiveCode.TensorGoal`](../formal/Ramsey/AdaptiveCode/TensorGoal.lean#L18-L28) | [`Ramsey.AdaptiveCode.tensor_bound`](../formal/Ramsey/AdaptiveCode/Tensor.lean#L162-L182) |
| [`Ramsey.AdaptiveCode.WindowGoal`](../formal/Ramsey/AdaptiveCode/WindowGoal.lean#L17-L21) | [`Ramsey.AdaptiveCode.window`](../formal/Ramsey/AdaptiveCode/Window.lean#L83-L136) |

## Shared

Further binary Ramsey results

### extended

[Pairs](extended/pairs.tsv) · [Recorded checks](extended/proof/)

| Proposition | Proof |
| --- | --- |
| [`Ramsey.Margin.WidthGoal`](../formal/Ramsey/Margin/Challenge.lean#L17-L28) | [`Ramsey.Margin.width_solution`](../formal/Ramsey/Margin/Width.lean#L35-L51) |
| [`Ramsey.Margin.AttackGoal`](../formal/Ramsey/Margin/Challenge.lean#L30-L42) | [`Ramsey.Margin.attack_solution`](../formal/Ramsey/Margin/Attack.lean#L18-L71) |
| [`BinaryRamsey.FiniteGoal`](../formal/Ramsey/Challenge.lean#L12-L14) | [`BinaryRamsey.finite_bound`](../formal/Ramsey/Solution.lean#L25-L27) |
| [`BinaryRamsey.Goal`](../formal/Ramsey/Challenge.lean#L8-L10) | [`BinaryRamsey.ramsey_dag`](../formal/Ramsey/Solution.lean#L39-L40) |
| [`BinaryRamsey.Minimum.Goal`](../formal/Ramsey/MinimumChallenge.lean#L48-L50) | [`BinaryRamsey.Minimum.joint`](../formal/Ramsey/MinimumSolution.lean#L94-L95) |
| [`BinaryRamsey.ParityTree.FiniteGoal`](../formal/Ramsey/TreeChallenge.lean#L40-L41) | [`BinaryRamsey.ParityTree.finite`](../formal/Ramsey/TreeSolution.lean#L27-L28) |
| [`BinaryRamsey.ParityTree.Goal`](../formal/Ramsey/TreeChallenge.lean#L37-L38) | [`BinaryRamsey.ParityTree.ramsey_tree`](../formal/Ramsey/TreeSolution.lean#L38-L38) |
| [`BinaryRamsey.ParityTree.Upper`](../formal/Ramsey/TreeChallenge.lean#L43-L46) | [`BinaryRamsey.ParityTree.upper`](../formal/Ramsey/Postorder.lean#L128-L132) |
| [`Ramsey.Boundary.ClusterGoal`](../formal/Ramsey/Boundary/Clusters.lean#L64-L70) | [`Ramsey.Boundary.cluster_solution`](../formal/Ramsey/Boundary/ClusterSolution.lean#L136-L141) |
| [`Ramsey.Boundary.IncidenceGoal`](../formal/Ramsey/Boundary/Incidence.lean#L51-L59) | [`Ramsey.Boundary.incidence_solution`](../formal/Ramsey/Boundary/IncidenceSolution.lean#L66-L71) |
| [`Ramsey.Critical.ColumnGoal`](../formal/Ramsey/Critical/Codimension.lean#L28-L31) | [`Ramsey.Critical.column_solution`](../formal/Ramsey/Critical/Columns.lean#L90-L104) |
| [`Ramsey.Critical.CoverGoal`](../formal/Ramsey/Critical/Codimension.lean#L33-L37) | [`Ramsey.Critical.cover_solution`](../formal/Ramsey/Critical/Columns.lean#L106-L123) |
| [`Ramsey.Critical.Goal`](../formal/Ramsey/Critical/Challenge.lean#L39-L44) | [`Ramsey.Critical.price`](../formal/Ramsey/Critical/Price.lean#L57-L72) |
| [`Ramsey.Critical.RamseyGoal`](../formal/Ramsey/Critical/Challenge.lean#L62-L70) | [`Ramsey.Critical.ramsey`](../formal/Ramsey/Critical/Solution.lean#L78-L83) |
| [`Ramsey.Critical.RestrictionGoal`](../formal/Ramsey/Critical/Restriction.lean#L31-L34) | [`Ramsey.Critical.restriction_solution`](../formal/Ramsey/Critical/RestrictionSolution.lean#L130-L149) |
| [`Ramsey.Critical.Sharp`](../formal/Ramsey/Critical/Challenge.lean#L56-L60) | [`Ramsey.Critical.sharp`](../formal/Ramsey/Critical/Star.lean#L162-L174) |
| [`Ramsey.Critical.Upper`](../formal/Ramsey/Critical/Challenge.lean#L46-L50) | [`Ramsey.Critical.short`](../formal/Ramsey/Critical/Cost.lean#L76-L81) |
| [`Ramsey.Near.LimitGoal`](../formal/Ramsey/Near/LimitChallenge.lean#L32-L34) | [`Ramsey.Near.limit`](../formal/Ramsey/Near/Limit.lean#L29-L44) |
| [`Ramsey.Near.Goal`](../formal/Ramsey/Near/Challenge.lean#L34-L37) | [`Ramsey.Near.solution`](../formal/Ramsey/Near/Result.lean#L78-L84) |
| [`Ramsey.Redundant.BinaryGoal`](../formal/Ramsey/Redundant/Challenge.lean#L38-L44) | [`Ramsey.Redundant.binary_cost`](../formal/Ramsey/Redundant/Solution.lean#L57-L69) |
| [`Ramsey.Redundant.UnitGoal`](../formal/Ramsey/Redundant/Challenge.lean#L31-L34) | [`Ramsey.Redundant.unit_cost`](../formal/Ramsey/Redundant/Unit.lean#L40-L73) |
| [`Ramsey.Shift.Goal`](../formal/Ramsey/Shift/Challenge.lean#L39-L48) | [`Ramsey.Shift.solution`](../formal/Ramsey/Shift/Solution.lean#L55-L66) |
| [`Ramsey.Shift.Upper`](../formal/Ramsey/Shift/Challenge.lean#L33-L37) | [`Ramsey.Shift.upper`](../formal/Ramsey/Shift/Upper.lean#L24-L42) |
| [`Ramsey.Slice.Goal`](../formal/Ramsey/Slice/Challenge.lean#L27-L29) | [`Ramsey.Slice.solution`](../formal/Ramsey/Slice/Solution.lean#L39-L49) |
| [`Ramsey.Spectrum.CapGoal`](../formal/Ramsey/Spectrum/Bounds.lean#L15-L22) | [`Ramsey.Spectrum.cap_solution`](../formal/Ramsey/Spectrum/Cap.lean#L142-L145) |
| [`Ramsey.Spectrum.GraphGoal`](../formal/Ramsey/Spectrum/Challenge.lean#L37-L44) | [`Ramsey.Spectrum.graph_solution`](../formal/Ramsey/Spectrum/Solution.lean#L17-L17) |
| [`Ramsey.Spectrum.ManyGoal`](../formal/Ramsey/Spectrum/Bounds.lean#L24-L28) | [`Ramsey.Spectrum.many_solution`](../formal/Ramsey/Spectrum/Many.lean#L63-L95) |
| [`Ramsey.Spectrum.PrefixGoal`](../formal/Ramsey/Spectrum/Challenge.lean#L46-L53) | [`Ramsey.Spectrum.prefix_solution`](../formal/Ramsey/Spectrum/Solution.lean#L19-L19) |
| [`Ramsey.Spectrum.PrimeGoal`](../formal/Ramsey/Spectrum/List.lean#L14-L24) | [`Ramsey.Spectrum.prime_solution`](../formal/Ramsey/Spectrum/Primes.lean#L64-L81) |
| [`Ramsey.Spectrum.SamplingGoal`](../formal/Ramsey/Spectrum/Challenge.lean#L26-L29) | [`Ramsey.Spectrum.sampling_solution`](../formal/Ramsey/Spectrum/Solution.lean#L11-L15) |
| [`Ramsey.Threshold.BoundaryGoal`](../formal/Ramsey/Threshold/Challenge.lean#L43-L48) | [`Ramsey.Threshold.boundary_bound`](../formal/Ramsey/Threshold/Boundary.lean#L409-L413) |
| [`Ramsey.Threshold.InfluenceGoal`](../formal/Ramsey/Threshold/Challenge.lean#L37-L41) | [`Ramsey.Threshold.influence_bound`](../formal/Ramsey/Threshold/Influence.lean#L539-L544) |
| [`Ramsey.Universal.CountGoal`](../formal/Ramsey/Universal/Challenge.lean#L43-L47) | [`Ramsey.Universal.count_solution`](../formal/Ramsey/Universal/Solution.lean#L83-L104) |
| [`Ramsey.Universal.Goal`](../formal/Ramsey/Universal/Challenge.lean#L37-L41) | [`Ramsey.Universal.solution`](../formal/Ramsey/Universal/Solution.lean#L69-L77) |
| [`Ramsey.Window.DirectGoal`](../formal/Ramsey/Window/Claim.lean#L39-L41) | [`Ramsey.Window.direct`](../formal/Ramsey/Window/Solution.lean#L105-L109) |
| [`Ramsey.Window.EstimatesGoal`](../formal/Ramsey/Window/Estimates.lean#L38-L39) | [`Ramsey.Window.estimates`](../formal/Ramsey/Window/Parameters.lean#L405-L410) |
| [`Ramsey.Window.SupportGoal`](../formal/Ramsey/Window/Weights.lean#L17-L20) | [`Ramsey.Window.grows`](../formal/Ramsey/Window/Growth.lean#L497-L499) |
| [`Ramsey.Window.Goal`](../formal/Ramsey/Window/Challenge.lean#L48-L50) | [`Ramsey.Window.solution`](../formal/Ramsey/Window/Solution.lean#L34-L38) |
| [`Ramsey.Window.LightGoal`](../formal/Ramsey/Window/Weights.lean#L29-L32) | [`Ramsey.Window.sparse`](../formal/Ramsey/Window/Light.lean#L381-L386) |
| [`Ramsey.Critical.Complement.ExampleGoal`](../formal/Ramsey/Critical/Complement.lean#L26-L29) | [`Ramsey.Critical.Complement.example_solution`](../formal/Ramsey/Critical/ComplementSolution.lean#L202-L242) |
| [`Ramsey.Critical.Complement.PairGoal`](../formal/Ramsey/Critical/Complement.lean#L18-L21) | [`Ramsey.Critical.Complement.pair_solution`](../formal/Ramsey/Critical/ComplementSolution.lean#L167-L169) |
| [`Ramsey.Near.Tradeoff.RateGoal`](../formal/Ramsey/Near/Rate.lean#L12-L17) | [`Ramsey.Near.Tradeoff.rate_solution`](../formal/Ramsey/Near/RateSolution.lean#L37-L68) |
| [`Ramsey.Near.Tradeoff.Goal`](../formal/Ramsey/Near/Tradeoff.lean#L44-L46) | [`Ramsey.Near.Tradeoff.solution`](../formal/Ramsey/Near/TradeSolution.lean#L57-L61) |
| [`Ramsey.Palette.Maximum.Goal`](../formal/Ramsey/Palette/MaximumChallenge.lean#L58-L61) | [`Ramsey.Palette.Maximum.tradeoff`](../formal/Ramsey/Palette/MaximumSolution.lean#L84-L90) |
| [`Ramsey.Window.Weighted.Goal`](../formal/Ramsey/Window/Weighted.lean#L17-L23) | [`Ramsey.Window.Weighted.solution`](../formal/Ramsey/Window/WeightedSolution.lean#L97-L123) |
| [`Ramsey.Simultaneous.StrongRegularGoal`](../formal/Ramsey/Simultaneous/Strong.lean#L15-L19) | [`Ramsey.Simultaneous.strong_regular`](../formal/Ramsey/Simultaneous/Degree.lean#L28-L32) |
| [`Ramsey.Simultaneous.StrongDegreeGoal`](../formal/Ramsey/Simultaneous/Strong.lean#L21-L26) | [`Ramsey.Simultaneous.strong_degree`](../formal/Ramsey/Simultaneous/Degree.lean#L34-L40) |
| [`Ramsey.Simultaneous.RegularGoal`](../formal/Ramsey/Simultaneous/Challenge.lean#L20-L24) | [`Ramsey.Simultaneous.regular_solution`](../formal/Ramsey/Simultaneous/Degree.lean#L45-L47) |
| [`Ramsey.Simultaneous.DegreeGoal`](../formal/Ramsey/Simultaneous/Challenge.lean#L26-L31) | [`Ramsey.Simultaneous.degree_solution`](../formal/Ramsey/Simultaneous/Degree.lean#L49-L51) |
| [`Ramsey.Simultaneous.StrongPrefixGoal`](../formal/Ramsey/Simultaneous/Strong.lean#L28-L33) | [`Ramsey.Simultaneous.strong_prefix`](../formal/Ramsey/Simultaneous/Prefix.lean#L73-L78) |
| [`Ramsey.Simultaneous.PrefixGoal`](../formal/Ramsey/Simultaneous/Challenge.lean#L38-L43) | [`Ramsey.Simultaneous.prefix_solution`](../formal/Ramsey/Simultaneous/Prefix.lean#L80-L83) |
| [`Ramsey.Scale.AttackGoal`](../formal/Ramsey/Scale/Budget.lean#L14-L21) | [`Ramsey.Scale.attack_solution`](../formal/Ramsey/Scale/Attack.lean#L16-L51) |
| [`Ramsey.Scale.LowerGoal`](../formal/Ramsey/Scale/Challenge.lean#L46-L49) | [`Ramsey.Scale.lower_solution`](../formal/Ramsey/Scale/Lower.lean#L16-L37) |
| [`Ramsey.Scale.RadiusGoal`](../formal/Ramsey/Scale/Challenge.lean#L60-L65) | [`Ramsey.Scale.radius_solution`](../formal/Ramsey/Scale/Radius.lean#L61-L70) |
| [`Ramsey.Scale.UpperGoal`](../formal/Ramsey/Scale/Challenge.lean#L21-L25) | [`Ramsey.Scale.upper_solution`](../formal/Ramsey/Scale/Upper.lean#L27-L32) |
| [`Ramsey.Scale.DegreeGoal`](../formal/Ramsey/Scale/Challenge.lean#L27-L32) | [`Ramsey.Scale.degree_solution`](../formal/Ramsey/Scale/Upper.lean#L34-L40) |
| [`Ramsey.Scale.PrefixGoal`](../formal/Ramsey/Scale/Challenge.lean#L34-L39) | [`Ramsey.Scale.prefix_solution`](../formal/Ramsey/Scale/Upper.lean#L89-L94) |
| [`Ramsey.Implant.CostGoal`](../formal/Ramsey/Implant/Budget.lean#L18-L31) | [`Ramsey.Implant.cost_solution`](../formal/Ramsey/Implant/Cost.lean#L17-L84) |
| [`Ramsey.Implant.PrimeGoal`](../formal/Ramsey/Implant/Challenge.lean#L41-L52) | [`Ramsey.Implant.prime_solution`](../formal/Ramsey/Implant/Primes.lean#L15-L36) |
| [`Ramsey.Implant.Goal`](../formal/Ramsey/Implant/Challenge.lean#L35-L39) | [`Ramsey.Implant.solution`](../formal/Ramsey/Implant/Solution.lean#L50-L70) |
| [`Ramsey.Spectrum.SquareGoal`](../formal/Ramsey/Spectrum/Square.lean#L13-L17) | [`Ramsey.Spectrum.square_solution`](../formal/Ramsey/Spectrum/SquareSolution.lean#L55-L65) |
| [`Ramsey.Implant.PriceGoal`](../formal/Ramsey/Implant/Optimum.lean#L35-L42) | [`Ramsey.Implant.price_solution`](../formal/Ramsey/Implant/PriceSolution.lean#L61-L79) |
| [`Ramsey.Implant.NearestGoal`](../formal/Ramsey/Implant/Optimum.lean#L44-L57) | [`Ramsey.Implant.nearest_solution`](../formal/Ramsey/Implant/NearestSolution.lean#L42-L62) |
| [`Ramsey.Scale.PreciseGoal`](../formal/Ramsey/Scale/Precise.lean#L16-L22) | [`Ramsey.Scale.precise_solution`](../formal/Ramsey/Scale/PreciseSolution.lean#L16-L51) |
| [`BinaryRamsey.JointPrefixGoal`](../formal/Ramsey/Scale/Joint.lean#L22-L25) | [`BinaryRamsey.joint_prefix`](../formal/Ramsey/Scale/JointSolution.lean#L48-L71) |
