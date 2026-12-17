module
public import Ramsey.CoreMix.Seed

/-! # A seed family meeting the finite hypotheses of the record bound -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Placement Index Token Tuple Forbidden)
variable {k q L M : ℕ} {V G : Type} [Fintype G] {f : Front}
  {R : Forbidden k V} {e : Fin k → Fin q → V} {A W B : Table (Fin k) (Fin q)}
  {g : Fin k → G} {E : G → G → Prop} {D : Fin k → Fin k → ℝ}
  {T Y : Fin k → Finset (Fin q)} {K : Fin k → Finset (Index k)}
  {active : Fin k → Fin q → Prop} {code : Fin k → Fin q → Token k L}
  {Z : Finset (Token k L)} {U : Token k L → Fin k → Finset (Fin q)} {c : ℝ}
  {z : Token k L} {π : Fin k → ℕ}

omit [Fintype G] in
theorem of_one (sl : Slices M e (retained g E) T K active code Z U)
    (hs : Large f T K L)
    (h : ∀ z ∈ Z, ∃ w, One f R e (retained g E) T K active code z w) :
    ReserveJanson.Prepared q L f.b.s f.minimum f.floor f.b.T R := by
  choose! w hw using h
  refine ⟨e,retained g E,K,active,code,Z,w,allowance f T K L,sl.placement,
    ⟨sl.alphabet,sl.many,sl.disjoint,fun _ hz => (hw _ hz).prob,?_⟩,?_,
    ⟨hs.localSize,hs.total,fun _ hz => (hw _ hz).short,fun _ hz => (hw _ hz).long⟩⟩
  · exact fun _ hz x hx i => ((hw _ hz).pins x hx i).2
  exact fun _ hz x hx => ⟨fun i => ((hw _ hz).pins x hx i).1,(hw _ hz).live x hx⟩

theorem combine_of (trimStart : PreparedTrimGoal) (joint : JointGoal) : CombineGoal := by
  intro k q L M V G _ f R e A g E D T K active code Z U c hk hq h ht hd hb sl hs hv
  let _ := Fin.pos_iff_nonempty.mp hk
  let _ := Fin.pos_iff_nonempty.mp hq
  obtain ⟨W,B,hh⟩ := ht.realize _ g E hd.irreflexive hd.symmetric
  exact of_one sl hs fun _ hz => one trimStart joint h ht.template hh hd hb sl hs (hv _ hz)

end Ramsey.CoreMix
