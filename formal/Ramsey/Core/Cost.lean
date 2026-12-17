module
public import Ramsey.Core.Cluster

@[expose] public section

/-! # Costs of a partial assignment to a homogeneous set

The initial choice of labels looks only at the total number of occurrences
of a label in the selected clauses. Each position may then use any of at
least half the labels in the homogeneous set. -/

noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Core

variable {I V R : Type} [Fintype I] [Fintype V] [Fintype R]

/-- A request specifies the two positions and their forbidden labels.
The graph determines which of the two colors it excludes. -/
structure Requests (I V R : Type) where
  first : R → I
  second : R → I
  left : R → V
  right : R → V
  ne : ∀ r, first r ≠ second r

namespace Requests
variable (D : Requests I V R)

def around (U : Finset R) (b : I) :=
  U.filter fun r => D.first r = b ∨ D.second r = b

def hits (b : I) (x : V) : Finset R :=
  univ.filter fun r => (D.first r = b ∧ D.left r = x) ∨ (D.second r = b ∧ D.right r = x)

def price (b : I) (x : V) := (D.hits b x).card

omit [Fintype R] in
private theorem count {Z : Type} [Fintype Z] (U : Finset R) (i : R → Z) :
    ∑ z, (U.filter (fun r => i r = z)).card = U.card := by
  have h (z) : (U.filter fun r => i r = z).card =
      ∑ r ∈ U, if i r = z then 1 else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  simp

omit [Fintype R] in
private theorem two {Z : Type} [Fintype Z] (U : Finset R) (i j : R → Z) :
    ∑ z, (U.filter (fun r => i r = z ∨ j r = z)).card ≤ 2 * U.card := by
  rw [two_mul]
  refine le_trans ?_ (le_of_eq (congrArg₂ (· + ·) (count U i) (count U j)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro r hr
  simp only [mem_filter,mem_union] at *
  tauto

omit [Fintype R] [Fintype V] in
theorem around_sum (U : Finset R) : ∑ b, (D.around U b).card ≤ 2 * U.card :=
  two U _ _

theorem price_sum : ∑ x, ∑ b, D.price b x ≤ 2 * Fintype.card R := by
  rw [sum_comm,← Fintype.sum_prod_type']
  have h := two univ (fun r => (D.first r,D.left r)) (fun r => (D.second r,D.right r))
  rw [Fintype.sum_prod_type] at h
  rw [Fintype.sum_prod_type]
  simpa [price,hits] using h

def cheap (C : Finset V) (b : I) (x : V) : Prop :=
  C.card * D.price b x ≤ 2 * ∑ y ∈ C, D.price b y

omit [Fintype I] [Fintype V] in
theorem available (C U : Finset V) (hu : 2 * U.card < C.card) (b : I) :
    ∃ x ∈ C, x ∉ U ∧ D.cheap C b x := by
  let T := C \ U
  have hT : C.card ≤ 2 * T.card := by
    have : C.card ≤ (C \ U).card + U.card := card_le_card_sdiff_add_card
    unfold T
    omega
  have hn : T.Nonempty := card_pos.mp (by omega)
  by_contra! h
  let W := ∑ x ∈ C, D.price b x
  have hl : T.card * (2 * W) < C.card * W := calc
    _ = ∑ _ ∈ T, 2*W := by simp
    _ < ∑ x ∈ T, C.card * D.price b x := by
      apply sum_lt_sum_of_nonempty hn
      intro x hx
      exact Nat.lt_of_not_ge (h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
    _ ≤ ∑ x ∈ C, C.card * D.price b x :=
      sum_le_sum_of_subset sdiff_subset
    _ = C.card * W := by rw [← mul_sum]
  nlinarith

def touched (H : Finset I) (f : I → V) :=
  H.biUnion fun b => D.hits b (f b)

theorem paid {C : Finset V} (hc : 0 < C.card)
    (hw : ∀ x ∈ C, Fintype.card V * (∑ b, D.price b x) ≤ 4 * Fintype.card R)
    {H : Finset I} {f : I → V} (hf : ∀ b ∈ H, D.cheap C b (f b)) :
    Fintype.card V * (D.touched H f).card ≤ 8 * Fintype.card R := by
  let N := Fintype.card V
  have h₁ : C.card * (D.touched H f).card ≤ 2 * ∑ x ∈ C, ∑ b, D.price b x := calc
    _ ≤ C.card * ∑ b ∈ H, D.price b (f b) :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ b ∈ H, 2 * ∑ x ∈ C, D.price b x := by
      rw [mul_sum]
      exact sum_le_sum hf
    _ = 2 * ∑ x ∈ C, ∑ b ∈ H, D.price b x := by
      rw [← mul_sum,sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum fun _ _ =>
      sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have h₂ : N * (∑ x ∈ C, ∑ b, D.price b x) ≤ C.card * (4 * Fintype.card R) := by
    rw [mul_sum]
    simpa using sum_le_sum hw
  apply Nat.le_of_mul_le_mul_left _ hc
  change C.card * (N * _) ≤ _
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left N h₁).trans ?_
  rw [mul_left_comm N 2]
  exact (Nat.mul_le_mul_left 2 h₂).trans (le_of_eq (by ring))

def load (H : Finset I) (f : I → V) (b : I) :=
  8 * (D.around univ b).card + (4 * Fintype.card V) * (D.around (D.touched H f) b).card

theorem load_sum {C : Finset V} (hc : 0 < C.card)
    (hw : ∀ x ∈ C, Fintype.card V * (∑ b, D.price b x) ≤ 4 * Fintype.card R)
    {H : Finset I} {f : I → V} (hf : ∀ b ∈ H, D.cheap C b (f b)) :
    ∑ b, D.load H f b ≤ 80 * Fintype.card R := by
  unfold load
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (D.around_sum univ))
    (Nat.mul_le_mul_left _ (D.around_sum (D.touched H f)))).trans ?_
  have h := D.paid hc hw hf
  rw [card_univ]
  nlinarith

end Requests
end Ramsey.Core
