module
public import Ramsey.Palette.Search
public import Ramsey.PCComplete

@[expose] public section

/-! # Bit search gives bounded-degree polynomial calculus

A node tests agreement on the bits asked above it. At a leaf the two
completed positions give a clique input, which we multiply by the remaining
path literals. At a query the two child tests add to the parent test as
formal polynomials. No Boolean axioms are needed.
-/

noncomputable section
open Finset Function MvPolynomial Ramsey
namespace BinaryRamsey.Branch

variable {m : ℕ} {F σ : Type} [Field F] [DecidableEq σ]

/-- Adjoin literals to an input one at a time, paying only for the bits
actually tested. For a negative literal use `p - X z * p`. -/
private theorem extend_cube {n : ℕ} {A : Set (MvPolynomial σ F)} {a : σ → Bool}
    {U : Finset σ} (h : cubeTest a U ∈ A) (T : Finset σ) (hd : (T ∪ U).card ≤ n) :
    PC A n (cubeTest a (T ∪ U)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [empty_union] at hd ⊢
    exact PC.input h ((cubeTest_degree _ _).trans hd)
  | insert z T _ ih =>
    rw [insert_union] at hd ⊢
    by_cases hz : z ∈ T ∪ U
    · rw [insert_eq_of_mem hz] at hd ⊢
      exact ih hd
    rw [card_insert_of_notMem hz] at hd
    have hp := ih (Nat.le_of_succ_le hd)
    have hm := PC.times z hp (by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, add_comm]
      exact (Nat.succ_le_succ (cubeTest_degree _ _)).trans hd)
    rw [cubeTest, prod_insert hz]
    cases a z
    · simpa [cubeTest, sub_eq_add_neg, add_mul] using PC.linear 1 (-1) hp hm
    · exact hm

private theorem split_cube (a : σ → Bool) {S : Finset σ} {z : σ} (hz : z ∉ S) :
    cubeTest (F := F) (update a z false) (insert z S) +
      cubeTest (update a z true) (insert z S) = cubeTest a S := by
  have child (v : Bool) : cubeTest (F := F) (update a z v) (insert z S) =
      (if v then X z else 1 - X z) * cubeTest a S := by
    rw [cubeTest, prod_insert hz, update_self, cubeTest]
    congr 1
    refine prod_congr rfl fun w hw => ?_
    rw [update_of_ne (show w ≠ z from fun e => hz (e ▸ hw))]
  rw [child false, child true]
  simp [sub_mul]

/-- The search leaf already contains the full two-block test. The order of
the positions is the order of the original CNF input. -/
private theorem leaf_cube {g : RG m} {a : Assignment m} {S : Finset (Variable m)}
    {i j : Position m} (hij : i < j) (hi : ∀ r, (i,r) ∈ S) (hj : ∀ r, (j,r) ∈ S)
    (bad : ¬(simple g).Adj (label a i) (label a j)) :
    ∃ U ⊆ S, cubeTest a U ∈ cliqueInputs (Positions m) F g := by
  let bits (k : Position m) : Finset (Variable m) := univ.image fun b => (k,b)
  have block (k : Position m) :
      cubeTest (F := F) a (bits k) = blockIndicator k (label a k) := by
    unfold bits
    rw [cubeTest, prod_image]
    · rfl
    · intro b _ c _ he
      exact congrArg Prod.snd he
  have hd : Disjoint (bits i) (bits j) := by
    rw [disjoint_left]
    intro z h₁ h₂
    obtain ⟨b,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨c,_,he⟩ := mem_image.mp h₂
    exact hij.ne (congrArg Prod.fst he).symm
  refine ⟨bits i ∪ bits j, union_subset ?_ ?_, (cliqueInputs_iff g _).mpr
    ⟨i,j,hij,_,_,bad,?_⟩⟩
  · exact image_subset_iff.mpr fun r _ => hi r
  · exact image_subset_iff.mpr fun r _ => hj r
  · rw [forbid, ← block i, ← block j]
    exact prod_union hd

/-- A partial search derives its path indicator in degree bounded by the
number of fixed bits plus the remaining search depth. -/
theorem Search.pc_cube {g : RG m} {a : Assignment m} {S : Finset (Variable m)} {n : ℕ}
    (h : Search (simple g) S a n) (F : Type) [Field F] :
    PC (cliqueInputs (Positions m) F g) (S.card + n) (cubeTest a S) := by
  induction h with
  | @leaf S a n i j hij hi hj bad =>
    obtain ⟨U,hU,hu⟩ := leaf_cube (F := F) hij hi hj bad
    have he : S ∪ U = S := union_eq_left.mpr hU
    simpa only [he] using extend_cube hu S (n := S.card + n) (by simp [he])
  | @split S a n z hz _ _ ihf iht =>
    have hd : (insert z S).card + n = S.card + (n+1) := by
      rw [card_insert_of_notMem hz]
      omega
    rw [hd] at ihf iht
    simpa only [one_smul, split_cube a hz] using PC.linear 1 1 ihf iht

/-- A depth-`n` search gives a degree-`n` refutation over every field. -/
theorem Search.pc {g : RG m} {a : Assignment m} {n : ℕ} (h : Search (simple g) ∅ a n)
    (F : Type) [Field F] : PC (cliqueInputs (Positions m) F g) n 1 := by
  simpa [cubeTest] using h.pc_cube F

end BinaryRamsey.Branch
