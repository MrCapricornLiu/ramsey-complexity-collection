module
public import Ramsey.TreeUpper.Prefix

/-! # Regular resolution from a sparse exceptional set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.TreeUpper
open Palette Palette.Maximum TreeProfile BinaryRamsey.Branch
open BinaryRamsey (Vertex Position)

variable {m d L : ℕ} {G : SimpleGraph (Vertex m)}

theorem slot_nonedge (idx : Fin d → Fin m) (E : Finset (Vertex m))
    (hG : ∀ x ∉ E, ∀ y ∉ E, (∀ u, x (idx u) = y (idx u)) → ¬G.Adj x y)
    {x y : Vertex m} (h : ∀ u, x (idx u) = y (idx u)) (he : slot E x = slot E y) :
    ¬G.Adj x y := by
  by_cases hx : x ∈ E
  · by_cases hy : y ∈ E
    · simp only [slot,hx,hy,↓reduceIte,Option.some.injEq] at he
      subst y
      exact G.irrefl
    simp [slot,hx,hy] at he
  by_cases hy : y ∈ E
  · simp [slot,hx,hy] at he
  exact hG x hx y hy h

/-- A nominal colouring outside E suffices. The bound counts every
occurrence of both children of each ordinary resolution node. -/
theorem prefix_tree_count (idx : Fin d → Fin m) (hi : Injective idx)
    (E : Finset (Vertex m)) (hE : E.card ≤ L)
    (hG : ∀ x ∉ E, ∀ y ∉ E, (∀ u, x (idx u) = y (idx u)) → ¬G.Adj x y)
    (hm : 2^d+L+1 ≤ 3*m) :
    ∃ k, k+1 ≤ 2*(2^(2*2^d + d*(L+1)) * terminal m L) ∧
      ∃ height, LiteralTree G ∅ ∅ height k := by
  let D := univ.image idx
  have hd : D.card = d := by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have hp : 2^D.card+E.card+1 ≤ (univ : Finset (Position m)).card := by
    simp only [hd,card_univ,Position,Fintype.card_fin]
    omega
  obtain ⟨P,_,hP⟩ := exists_subset_card_eq hp
  have hc : Control G ∅ (fun _ => false) P E D := by
    intro b _ i _ j _ hh he
    exact slot_nonedge idx E hG (fun u => hh _ (mem_image_of_mem idx (mem_univ u))) he
  obtain ⟨k,hk,C,hC,hproof⟩ := descend D P E hE hP hc
  have h : C = ∅ := by simpa [pathClause] using hC
  subst C
  exact ⟨k,by simpa only [hd] using hk,hproof⟩

end Ramsey.TreeUpper
