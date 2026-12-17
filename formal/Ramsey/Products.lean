module
public import Ramsey.DepthFour

@[expose] public section

/-! # Counting distinct nonzero Boolean products

The dictionary definition used by the size proof has the same optimum as
the sum-of-products presentation. Repetitions and zero products are
allowed at every line and cost is a cardinality across all lines.
-/

noncomputable section
open scoped Classical BigOperators
namespace Ramsey.Parity

variable {σ : Type} {w s n : ℕ} {L : Set (Point σ) → Prop}

def IsProduct (w : ℕ) (f : Func σ) : Prop :=
  ∃ (ι : Type) (S : Finset ι) (p : ι → Func σ), (∀ i ∈ S, p i ∈ V σ w) ∧ f = ∏ i ∈ S, p i

/-- A line is a sum of its family of (possibly repeated) terms. -/
structure ProductProof (Initial : Set (Point σ) → Prop) (w n : ℕ) where
  count : Fin n → ℕ
  term : (i : Fin n) → Fin (count i) → Func σ
  product : ∀ i j, IsProduct w (term i j)
  line : Fin n → Func σ
  shape : ∀ i, line i = ∑ j, term i j
  rule : ∀ i, Initial {x | line i x ≠ 0} ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, line i x ≠ 0 → line j x ≠ 0 ∨ line k x ≠ 0
  root : ∃ i, line i = 1

def ProductProof.used (π : ProductProof L w n) : Finset (Func σ) :=
  (Finset.univ.biUnion fun i => Finset.univ.image (π.term i)).erase 0

theorem ProductProof.mem_used (π : ProductProof L w n) (f : Func σ) :
    f ∈ π.used ↔ f ≠ 0 ∧ ∃ i j, π.term i j = f := by
  simp [used]

/-- Charge once per distinct nonzero product function. -/
theorem ProductProof.dictionary (π : ProductProof L w n) :
    ∃ D : DepthFour L w π.used.card n, D.line = π.line := by
  have ht : ∀ f : ↥π.used, ∃ A ≤ V σ w, zeroTest A = f.val := by
    intro f
    obtain ⟨_,i,j,hij⟩ := (π.mem_used f).mp f.property
    obtain ⟨ι,S,p,hp,he⟩ := π.product i j
    rw [← hij,he]
    exact product_test S p hp
  choose A ha ha' using ht
  let e := π.used.equivFin
  refine ⟨⟨fun i => A (e.symm i), fun i => ha _, π.line, ?_, π.rule, π.root⟩,rfl⟩
  intro i
  rw [π.shape]
  apply Submodule.sum_mem
  intro j _
  by_cases hz : π.term i j = 0
  · rw [hz]
    exact Submodule.zero_mem _
  let f : ↥π.used := ⟨_,(π.mem_used _).mpr ⟨hz,i,j,rfl⟩⟩
  exact Submodule.subset_span ⟨e f,by simpa only [e.symm_apply_apply] using ha' f⟩

theorem zeroTest_product [Fintype σ] {A : Space σ} (h : A ≤ V σ w) :
    IsProduct w (zeroTest A) := by
  let : Fintype A := Fintype.ofFinite _
  refine ⟨A,Finset.univ,fun f => 1 - f.val,fun f _ =>
    Submodule.sub_mem _ (one_V _ _) (h f.property),?_⟩
  funext x
  rw [zeroTest,Finset.prod_apply]
  split
  next he =>
    exact (Finset.prod_eq_one fun f _ => by simp [he f.val f.property]).symm
  next he =>
    push Not at he
    obtain ⟨f,hf,hx⟩ := he
    have hon : f x = 1 := (show ∀ y : K, y ≠ 0 → y = 1 by decide) _ hx
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨f,hf⟩ : A)) (by simp [hon])).symm

/-- Each span element is a sum of a subset of the dictionary, even if
the dictionary is not linearly independent. -/
private theorem sum_binary (T : Finset (Func σ)) {f : Func σ}
    (hf : f ∈ Submodule.span K (T : Set (Func σ))) :
    ∃ R : Finset (Func σ), R ⊆ T ∧ f = ∑ x ∈ R, x := by
  obtain ⟨c,_,he⟩ := Submodule.mem_span_finset.mp hf
  refine ⟨T.filter fun x => c x = 1, Finset.filter_subset _ _, ?_⟩
  rw [← he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : c x = 1
  · simp [h]
  · simp [(show ∀ y : K, y ≠ 1 → y = 0 by decide) _ h]

theorem DepthFour.products [Fintype σ] (π : DepthFour L w s n) :
    ∃ D : ProductProof L w n, D.line = π.line ∧ D.used.card ≤ s := by
  let T := Finset.univ.image fun i => zeroTest (π.atom i)
  have ht (i : Fin n) : π.line i ∈ Submodule.span K (T : Set (Func σ)) := by
    simpa only [T, Finset.coe_image, Finset.coe_univ, Set.image_univ] using π.shape i
  choose R hr he using fun i => sum_binary T (ht i)
  let t := fun (i : Fin n) (j : Fin (R i).card) => ((R i).equivFin.symm j).val
  have ht' (i : Fin n) (j : Fin (R i).card) : t i j ∈ T :=
    hr i ((R i).equivFin.symm j).property
  have hp (i : Fin n) (j : Fin (R i).card) : IsProduct w (t i j) := by
    obtain ⟨r,_,h⟩ := Finset.mem_image.mp (ht' i j)
    rw [← h]
    exact zeroTest_product (π.bound r)
  have hs (i : Fin n) : π.line i = ∑ j, t i j := by
    rw [he, ← Finset.sum_attach]
    exact Fintype.sum_equiv (R i).equivFin _ _ (fun j => by simp [t])
  let D : ProductProof L w n := ⟨fun i => (R i).card,t,hp,π.line,hs,π.rule,π.root⟩
  refine ⟨D,rfl,le_trans (Finset.card_le_card (t:=T) ?_) ?_⟩
  · intro f hf
    obtain ⟨_,i,j,rfl⟩ := (D.mem_used f).mp hf
    exact ht' i j
  · exact Finset.card_image_le.trans (by simp)

end Ramsey.Parity
