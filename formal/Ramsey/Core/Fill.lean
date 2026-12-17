module
public import Ramsey.Core.Heavy
public import Ramsey.Core.Light

@[expose] public section

/-! # Every small collection of Ramsey clauses is satisfiable

Fill the heavy positions with distinct labels of one color. For each
remaining position exclude all labels from touched incident requests,
then use the elementary counting argument for light positions.
-/

noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Core.Requests

variable {I V R : Type} [Fintype I] [Fintype V] [Nonempty V] [Fintype R]
variable (D : Requests I V R)

/-- A family of t requests can always be met if 1024t ≤ m (2^m)^2.
No assumptions on the graph, the number of positions, or duplicates. -/
theorem fill (g : BitsGraph V) (m : ℕ) (hm : 4 ≤ m)
    (hv : Fintype.card V = 2^m) (ht : 1024 * Fintype.card R ≤ m * (Fintype.card V)^2) :
    ∃ (c : Bool) (a : I → V), ∀ r, a (D.first r) = D.left r → a (D.second r) = D.right r →
      D.left r ≠ D.right r ∧ edge g (D.left r) (D.right r) = c := by
  obtain ⟨c,H,f,hf,hload⟩ := D.assign g m hm hv ht
  let S := univ \ H
  let T := D.touched H f
  let B (b : I) := D.around T b
  let p (b : I) (r : R) := if D.first r = b then D.left r else D.right r
  let A (b : I) (x : V) := x ∉ (B b).image (p b)
  have hA (b) (hb : b ∈ S) : 4*(univ.filter fun x => ¬ A b x).card ≤ Fintype.card V := by
    have h : (univ.filter fun x => ¬ A b x).card ≤ (B b).card := by
      refine le_trans ?_ (card_image_le (s:=B b) (f:=p b))
      exact card_le_card fun x hx => not_not.mp (mem_filter.mp hx).2
    refine (Nat.mul_le_mul_left _ h).trans ?_
    have he := hload b (mem_sdiff.mp hb).2
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=V))
    rw [mul_left_comm,← mul_assoc,← sq]
    exact le_trans (Nat.le_add_left _ _) he
  have hL (b) (hb : b ∈ S) : 8 * (D.around univ b).card ≤ (Fintype.card V)^2 :=
    le_trans (Nat.le_add_right _ _) (hload b (mem_sdiff.mp hb).2)
  obtain ⟨a,ha,hr⟩ := light D.first D.second D.left D.right D.ne S A (by convert hA using 1; congr!) hL
  refine ⟨c,fun i => if i ∈ H then f i else a i,?_⟩
  intro r hu hv'
  by_cases hi : D.first r ∈ H <;> by_cases hj : D.second r ∈ H <;> simp [hi,hj] at hu hv'
  · rw [← hu,← hv']
    exact hf _ hi _ hj (D.ne r)
  · have hy : r ∈ T := mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨mem_univ _,.inl ⟨rfl,hu.symm⟩⟩⟩
    have hb : r ∈ B (D.second r) := mem_filter.mpr ⟨hy,.inr rfl⟩
    exact (ha _ (mem_sdiff.mpr ⟨mem_univ _,hj⟩)
      (mem_image.mpr ⟨r,hb,by simp [p,D.ne r,hv']⟩)).elim
  · have hy : r ∈ T := mem_biUnion.mpr ⟨_,hj,mem_filter.mpr ⟨mem_univ _,.inr ⟨rfl,hv'.symm⟩⟩⟩
    have hb : r ∈ B (D.first r) := mem_filter.mpr ⟨hy,.inl rfl⟩
    exact (ha _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
      (mem_image.mpr ⟨r,hb,by simp [p,hu]⟩)).elim
  · exact (hr r (by simp [S,hi]) (by simp [S,hj]) hu hv').elim

end Ramsey.Core.Requests
