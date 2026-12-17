module
public import Ramsey.Products

@[expose] public section

/-! # The initial supports of a sum-of-products proof

The span of all initial lines has a basis chosen from them. Its size is
at most the number of charged product functions. Its supports cover the
cube, even when the representations of different lines share terms.
-/

noncomputable section
open scoped Classical BigOperators
open Submodule Module
namespace Ramsey.Parity

variable {σ : Type} {w n : ℕ} {L : Set (Point σ) → Prop}

theorem ProductProof.small_basis [Fintype σ] (π : ProductProof L w n) :
    ∃ T : Finset (Func σ), T.card ≤ π.used.card ∧
      (∀ f ∈ T, L {x | f x ≠ 0}) ∧ ∀ x, ∃ f ∈ T, f x ≠ 0 := by
  let I := {f : Func σ | (∃ i, π.line i = f) ∧ L {x | f x ≠ 0}}
  obtain ⟨T,ht,hcard,hspan,_⟩ := exists_finset_span_eq_linearIndepOn K I
  have hle : span K I ≤ span K (π.used : Set (Func σ)) := by
    apply span_le.mpr
    rintro _ ⟨⟨i,rfl⟩,_⟩
    rw [π.shape]
    apply Submodule.sum_mem
    intro j _
    by_cases h : π.term i j = 0
    · rw [h]
      exact zero_mem _
    exact subset_span ((π.mem_used _).mpr ⟨h,i,j,rfl⟩)
  refine ⟨T,?_,fun f hf => (ht hf).2,?_⟩
  · rw [hcard]
    exact (finrank_mono hle).trans (finrank_span_finset_le_card (R:=K) π.used)
  intro x
  by_contra! hx
  have hi (f) (hf : f ∈ I) : f x = 0 := by
    have hm : f ∈ span K (T : Set (Func σ)) := hspan.symm ▸ subset_span hf
    refine Submodule.span_induction (p:=fun g _ => g x = 0) ?_ rfl ?_ ?_ hm
    · exact hx
    · intro f g _ _ h g'
      simp [h,g']
    · intro a f _ h
      simp [h]
  have hline (i : Fin n) : π.line i x = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases π.rule i with h | ⟨j,k,hj,hk,h⟩
      · exact hi _ ⟨⟨i,rfl⟩,h⟩
      by_contra hn
      exact (h x hn).elim (fun f => f (ih j hj)) (fun f => f (ih k hk))
  obtain ⟨i,hi'⟩ := π.root
  simpa [hi'] using hline i

def SupportedBy (A : Set (Func σ)) (U : Set (Point σ)) : Prop :=
  ∃ P ∈ A, ∀ x ∈ U, P x ≠ 0

theorem ProductProof.small_cover [Fintype σ] {A : Set (Func σ)}
    (π : ProductProof (SupportedBy A) w n) :
    ∃ U : Finset (Func σ), (↑U : Set _) ⊆ A ∧ (∀ x, ∃ f ∈ U, f x ≠ 0) ∧
      U.card ≤ π.used.card := by
  obtain ⟨T,ht,hi,hc⟩ := π.small_basis
  choose P hp hs using fun i : T => hi i i.property
  refine ⟨Finset.univ.image P,?_,?_,Finset.card_image_le.trans (by simpa using ht)⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact hp i
  · intro x
    obtain ⟨f,hf,h⟩ := hc x
    let i : T := ⟨f,hf⟩
    exact ⟨P i,Finset.mem_image_of_mem _ (Finset.mem_univ i),hs i x h⟩

/-- Assign each point to the first input it violates. All prefix sums
then share the same dictionary of n products. -/
theorem disjoint_products (P : Fin n → Func σ) (hp : ∀ i, P i ∈ V σ w)
    {A : Set (Func σ)} (ha : ∀ i, P i ∈ A) (hc : ∀ x, ∃ i, P i x ≠ 0) :
    Nonempty (DepthFour (SupportedBy A) w n (n+n)) := by
  let D := fun i : Fin n => P i * ∏ j ∈ Finset.Iio i, (1 - P j)
  let H := fun i : Fin n => ∑ j ∈ Finset.Iic i, D j
  have hd (i : Fin n) (x : Point σ) :
      D i x ≠ 0 ↔ P i x ≠ 0 ∧ ∀ j < i, P j x = 0 := by
    simp only [D,Pi.mul_apply,Finset.prod_apply,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
      Finset.mem_Iio,Pi.sub_apply,Pi.one_apply]
    have h : ∀ y : K, 1-y ≠ 0 ↔ y = 0 := by decide
    simp only [h]
  have ht (i) : ∃ B ≤ V σ w, zeroTest B = D i := by
    let U : Fin n → Func σ := fun j => if j = i then P i else 1-P j
    have hu (j) (_ : j ∈ insert i (Finset.Iio i)) : U j ∈ V σ w := by
      unfold U
      split
      · exact hp i
      · exact Submodule.sub_mem _ (one_V _ _) (hp j)
    obtain ⟨B,hB,he⟩ := product_test _ U hu
    refine ⟨B,hB,he.trans ?_⟩
    rw [Finset.prod_insert (by simp)]
    have hi : U i = P i := by simp [U]
    rw [hi]
    exact congrArg (P i * ·) (Finset.prod_congr rfl fun j hj =>
      ite_eq_right (Finset.mem_Iio.mp hj).ne)
  choose B hb he using ht
  let M := span K (Set.range fun j => zeroTest (B j))
  have hm (i) : D i ∈ M := subset_span ⟨i,he i⟩
  have hH (i : Fin n) (x : Point σ) :
      H i x ≠ 0 ↔ ∃ j ≤ i, P j x ≠ 0 := by
    unfold H
    rw [Finset.sum_apply]
    constructor
    · intro h
      obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact ⟨j,Finset.mem_Iic.mp hj,((hd j x).mp hj').1⟩
    rintro ⟨j,hj,hj'⟩
    let S := Finset.univ.filter fun u => P u x ≠ 0
    have hs : S.Nonempty := ⟨j,by simp [S,hj']⟩
    let t := S.min' hs
    have hti : t ≤ i := (S.min'_le _ (show j ∈ S by simp [S,hj'])).trans hj
    have hon : D t x ≠ 0 := by
      refine (hd _ x).mpr ⟨(Finset.mem_filter.mp (S.min'_mem hs)).2,?_⟩
      intro l hl
      by_contra hl'
      exact hl.not_ge (S.min'_le l (by simp [S,hl']))
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_Iic.mpr hti)]
    · exact hon
    intro u _ hut
    by_contra hn
    obtain ⟨hu,hu'⟩ := (hd u x).mp hn
    have htu : t ≤ u := S.min'_le u (by simp [S,hu])
    exact ((hd _ x).mp hon).1 (hu' t (htu.lt_of_ne hut.symm))
  let line : Fin (n+n) → Func σ := Fin.addCases D H
  refine ⟨⟨B,hb,line,?_,?_,?_⟩⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [line] using hm i
    | right i =>
      rw [show line _ = H i from Fin.addCases_right i]
      exact Submodule.sum_mem _ fun j _ => hm j
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [show line _ = D i from Fin.addCases_left i]
      exact .inl ⟨_,ha i,fun x hx => ((hd i x).mp hx).1⟩
    | right i =>
      have hlt : i.castAdd n < i.natAdd n := by
        change i.val < n + i.val
        omega
      by_cases hi : i.val = 0
      · refine .inr ⟨i.castAdd n,i.castAdd n,hlt,hlt,?_⟩
        simp only [line,Fin.addCases_left,Fin.addCases_right,hH,hd,or_self]
        rintro x ⟨j,hj,hx⟩
        have e : j = i := by omega
        exact ⟨e ▸ hx,fun u hu => by omega⟩
      · let u : Fin n := ⟨i.val-1,by omega⟩
        have hu : u.natAdd n < i.natAdd n := by simp [Fin.lt_def,u]; omega
        refine .inr ⟨i.castAdd n,u.natAdd n,hlt,hu,?_⟩
        simp only [line,Fin.addCases_left,Fin.addCases_right,hH,hd]
        rintro x ⟨j,hj,hx⟩
        by_cases hold : ∃ z ≤ u, P z x ≠ 0
        · exact .inr hold
        push Not at hold
        left
        have hzero (z) (hz : z < i) : P z x = 0 :=
          hold z (by change z.val ≤ i.val-1; omega)
        exact ⟨(hj.eq_or_lt.resolve_right fun h => hx (hzero j h)) ▸ hx,hzero⟩
  · obtain ⟨j,_⟩ := hc (fun _ => false)
    have hn := j.isLt
    let last : Fin n := ⟨n-1,by omega⟩
    refine ⟨last.natAdd n,?_⟩
    funext x
    have h : H last x ≠ 0 := by
      obtain ⟨i,hi⟩ := hc x
      exact (hH last x).mpr ⟨i,by change i.val ≤ n - 1; omega,hi⟩
    simpa only [line,Fin.addCases_right,Pi.one_apply] using (show ∀ y : K, y ≠ 0 → y = 1 by decide) _ h

/-- With input falsity indicators in V σ w the optimal number of distinct
nonzero products is the minimum number of input supports covering the cube. -/
theorem ProductProof.exact_size [Fintype σ] {A : Set (Func σ)}
    (hA : ∀ P ∈ A, P ∈ V σ w) :
    (∃ l, ∃ π : ProductProof (SupportedBy A) w l, π.used.card ≤ n) ↔
      ∃ U : Finset (Func σ), (↑U : Set _) ⊆ A ∧ (∀ x, ∃ f ∈ U, f x ≠ 0) ∧ U.card ≤ n := by
  constructor
  · rintro ⟨l,π,hπ⟩
    obtain ⟨U,hu,hc,hs⟩ := π.small_cover
    exact ⟨U,hu,hc,hs.trans hπ⟩
  rintro ⟨U,hu,hc,hs⟩
  let e := U.equivFin
  let P := fun i => (e.symm i).val
  have hp (i) : P i ∈ A := hu (e.symm i).property
  have hc' (x) : ∃ i, P i x ≠ 0 := by
    obtain ⟨f,hf,hfx⟩ := hc x
    exact ⟨e ⟨f,hf⟩,by simpa [P] using hfx⟩
  obtain ⟨D⟩ := disjoint_products P (fun i => hA _ (hp i)) hp hc'
  obtain ⟨π,_,hπ⟩ := D.products
  exact ⟨_,π,hπ.trans hs⟩

end Ramsey.Parity
