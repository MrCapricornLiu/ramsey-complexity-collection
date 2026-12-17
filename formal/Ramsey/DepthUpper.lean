module
public import Ramsey.DepthFour
public import Ramsey.PCComplete
public import Ramsey.Completeness

@[expose] public section

/-! # One product per parity clause -/
noncomputable section
open Ramsey Ramsey.Parity
open scoped BigOperators Classical
namespace BinaryRamsey

variable {m w s n : ℕ}

/-- Linear span of the truth indicators of all equations in C. -/
def clauseSpace (C : Clause m) : Space (Variable m) :=
  Submodule.span K (truth '' (C : Set (Equation m)))

theorem clauseSpace_le (C : Clause m) : clauseSpace C ≤ V (Variable m) 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,_,rfl⟩
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ => coord_V _)
    (Submodule.smul_mem _ _ (one_V _ 1))

theorem clauseSpace_support (C : Clause m) (a : Assignment m) :
    zeroTest (clauseSpace C) a ≠ 0 ↔ a ∈ falseSet C := by
  have he : (∀ g ∈ clauseSpace C, g a = 0) ↔ a ∈ falseSet C := by
    constructor
    · rintro h ⟨u,hu,hv⟩
      exact (truth_zero a u).mp (h _ (Submodule.subset_span ⟨u,hu,rfl⟩)) hv
    · intro h f hf
      refine Submodule.span_induction (p:=fun g _ => g a = 0) ?_ rfl ?_ ?_ hf
      · rintro _ ⟨u,hu,rfl⟩
        exact (truth_zero a u).mpr fun hv => h ⟨u,hu,hv⟩
      · intro p q _ _ hp hq
        simp [hp,hq]
      · intro c p _ hp
        simp [hp]
  rw [zeroTest]
  split
  · exact iff_of_true one_ne_zero (he.mp ‹_›)
  · exact iff_of_false (not_not.mpr rfl) (he.not.mp ‹_›)

/-- Arity-two semantic sums of products include the syntactic parity
system, with no increase even if one charges an atom for every line. -/
def depthProof (g : RG m) (π : Refutation (simple g) n) (hw : 1 ≤ w) :
    DepthFour (leaf (Positions m) g) w n n where
  atom i := clauseSpace (π.line i)
  bound i := (clauseSpace_le _).trans (V_mono _ hw)
  line i := zeroTest (clauseSpace (π.line i))
  shape i := Submodule.subset_span ⟨i,rfl⟩
  rule i := by
    simp only [clauseSpace_support]
    exact (affineProof g π).rule i
  root := by
    obtain ⟨i,hi⟩ := π.root
    refine ⟨i,?_⟩
    funext a
    have he : zeroTest (clauseSpace (π.line i)) a ≠ 0 :=
      (clauseSpace_support _ a).mpr (by simp [falseSet,hi,Sat])
    exact (show ∀ v : K, v ≠ 0 → v = 1 by decide) _ he

theorem Unsat.depth_complete (g : RG m) (h : Unsat (simple g)) (hw : 1 ≤ w) :
    ∃ n, n+1 = 3*2^(3*m*m+1) ∧ Nonempty (DepthFour (leaf (Positions m) g) w n n) := by
  obtain ⟨n,hn,⟨π⟩⟩ := h.exists_refutation_size
  exact ⟨n,hn,⟨depthProof g π hw⟩⟩

end BinaryRamsey
