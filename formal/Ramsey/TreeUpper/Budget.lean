module
public import Ramsey.TreeProfile.Goal

/-! # Counting leaf occurrences in a regular resolution tree -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.TreeUpper
open Palette Palette.Maximum TreeProfile BinaryRamsey.Branch
open BinaryRamsey (Vertex Position)

variable {m N M : ℕ} {G : SimpleGraph (Vertex m)}
    {S : Finset (Variable m)} {a b : Assignment m}

/-- The completion agrees with the path on every previously queried bit. -/
def Fits (S : Finset (Variable m)) (a b : Assignment m) : Prop :=
  ∀ z ∈ S, b z = a z

theorem Fits.parent {z : Variable m} {v : Bool} (hz : z ∉ S)
    (h : Fits (insert z S) (update a z v) b) : Fits S a b := by
  intro w hw
  rw [h _ (mem_insert_of_mem hw),update_of_ne (show w ≠ z from fun e => hz (e ▸ hw))]

/-- At most N leaves, hence at most 2N-1 total nodes. As in
BinaryRamsey.Branch, a subtree may omit some path literals. -/
def Budget (G : SimpleGraph (Vertex m)) (S : Finset (Variable m))
    (a : Assignment m) (N : ℕ) : Prop :=
  ∃ k, k + 1 ≤ 2*N ∧ ∃ C ⊆ pathClause a S, ∃ h, LiteralTree G S C h k

theorem Budget.mono (t : Budget G S a N) (h : N ≤ M) : Budget G S a M := by
  obtain ⟨k,hk,u⟩ := t
  exact ⟨k,hk.trans (Nat.mul_le_mul_left _ h),u⟩

theorem Budget.leaf (i j : Position m) (hij : i < j)
    (hi : ∀ r, (i,r) ∈ S) (hj : ∀ r, (j,r) ∈ S)
    (bad : ¬G.Adj (label a i) (label a j)) : Budget G S a 1 := by
  have sub (x : Position m) (hx : ∀ r, (x,r) ∈ S) :
      mismatch x (label a x) ⊆ pathClause a S := by
    intro l hl
    obtain ⟨r,_,rfl⟩ := mem_image.mp hl
    exact mem_image.mpr ⟨(x,r),hx r,rfl⟩
  exact ⟨1,le_rfl,_,union_subset (sub i hi) (sub j hj),0,.input ⟨i,j,hij,_,_,bad,rfl⟩⟩

/-- The complete pivot step has the same two pruning cases as the
compiler in Ramsey.Palette.Compile. Sum the two leaf budgets. -/
theorem Budget.split {z : Variable m} (hz : z ∉ S)
    (hf : Budget G (insert z S) (update a z false) N)
    (ht : Budget G (insert z S) (update a z true) M) : Budget G S a (N+M) := by
  obtain ⟨l,hl,A,hA,n,tA⟩ := ht
  obtain ⟨r,hr,B,hB,q,tB⟩ := hf
  rw [path_insert a hz] at hA hB
  by_cases ha : ({z},false) ∈ A
  · by_cases hb : ({z},true) ∈ B
    · have hs : A.erase ({z},false) ∪ B.erase ({z},true) ⊆ pathClause a S :=
        union_subset (subset_insert_iff.mp hA) (subset_insert_iff.mp hB)
      refine ⟨l+r+1,by omega,_,hs,max n q+1,.resolve z hz ?_ ?_ ?_⟩
      · intro v hv
        obtain ⟨w,hw,e⟩ := mem_image.mp (hs hv)
        exact hz ((show w = z from singleton_injective (congrArg Prod.fst e)) ▸ hw)
      · rw [insert_erase ha]
        exact tA.relax Subset.rfl (le_max_left _ _)
      rw [insert_erase hb]
      exact tB.relax Subset.rfl (le_max_right _ _)
    exact ⟨r,by omega,B,(subset_insert_iff_of_notMem hb).mp hB,q,tB.relax (subset_insert _ _) le_rfl⟩
  exact ⟨l,by omega,A,(subset_insert_iff_of_notMem ha).mp hA,n,tA.relax (subset_insert _ _) le_rfl⟩

/-- Query every fresh bit of T and attach a tree at each answer. -/
theorem Budget.batch (T : Finset (Variable m))
    (next : ∀ b, Fits S a b → Budget G (S ∪ T) b N) : Budget G S a (2^T.card*N) := by
  induction T using Finset.induction_on generalizing S a with
  | empty => simpa using next a (fun _ _ => rfl)
  | @insert z T hz ih =>
    rw [card_insert_of_notMem hz,pow_succ,Nat.mul_two,add_mul]
    by_cases hs : z ∈ S
    · refine (ih ?_).mono (Nat.le_add_right _ _)
      intro b hb
      simpa only [union_insert,insert_eq_of_mem (mem_union_left T hs)] using next b hb
    have child (v : Bool) : Budget G (insert z S) (update a z v) (2^T.card*N) := by
      refine ih ?_
      intro b hb
      rw [insert_union_comm]
      exact next b (hb.parent hs)
    exact Budget.split hs (child false) (child true)

/-- Once a colliding pair is known, read both full names to obtain
one of the original input clauses. -/
theorem Budget.pair (i j : Position m) (hij : i < j)
    (bad : ∀ b, Fits S a b → ¬G.Adj (label b i) (label b j)) : Budget G S a (2^(2*m)) := by
  let T := ({i,j} : Finset (Position m)) ×ˢ (univ : Finset (Fin m))
  have ht : T.card = 2*m := by rw [card_product,card_pair hij.ne,card_univ,Fintype.card_fin]
  rw [← ht,← mul_one (2^T.card)]
  refine Budget.batch T ?_
  intro b hb
  exact Budget.leaf i j hij (by simp [T]) (by simp [T]) (bad b hb)

end Ramsey.TreeUpper
