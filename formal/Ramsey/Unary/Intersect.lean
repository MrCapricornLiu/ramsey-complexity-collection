module
public import Ramsey.Unary.Pairs

/-! # Intersection sizes of two uniformly random sets -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary.Pairs

variable {V : Type} [Fintype V] {n h t : ℕ}

private lemma desc_le (ht : t ≤ h) (hh : h ≤ n) :
    h.descFactorial t * n^t ≤ n.descFactorial t * h^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₁ : (h-t)*n ≤ (n-t)*h := by
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left t hh) _
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ',pow_succ']
    rw [mul_mul_mul_comm (h-t), mul_mul_mul_comm (n-t)]
    exact Nat.mul_le_mul h₁ (ih (by omega))

private lemma ratio (ht : t ≤ h) (hh : h ≤ n) :
    (n-t).choose (h-t) * n^t ≤ h^t * n.choose h := by
  have hd := desc_le ht hh
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,mul_assoc,mul_assoc] at hd
  have he := Nat.le_of_mul_le_mul_left hd (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (ht.trans hh))
  calc
    _ = n.choose h * (h.choose t * n^t) := by rw [← mul_assoc,← Nat.choose_mul ht]; ring
    _ ≤ n.choose h * (n.choose t * h^t) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

private lemma meet_card {A : Finset V} (ha : A.card = h) :
    ((powersetCard h (univ : Finset V)).filter fun B => (A ∩ B).card = t).card ≤
      h.choose t * (Fintype.card V - t).choose (h-t) := by
  let family (D : Finset V) := (powersetCard (h-t) (univ \ D)).image (fun B => D ∪ B)
  have hs : ((powersetCard h (univ : Finset V)).filter fun B => (A ∩ B).card = t) ⊆
      (powersetCard t A).biUnion family := by
    intro B hb
    obtain ⟨hm,he⟩ := mem_filter.mp hb
    have hc := (mem_powersetCard.mp hm).2
    let D := A ∩ B
    have hd : D.card = t := he
    have hdb : D ⊆ B := inter_subset_right
    refine mem_biUnion.mpr ⟨D,mem_powersetCard.mpr ⟨inter_subset_left,hd⟩,?_⟩
    refine mem_image.mpr ⟨B \ D,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    · rw [card_sdiff_of_subset hdb,hc,hd]
    · exact union_sdiff_of_subset hdb
  apply (card_le_card hs).trans
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ powersetCard t A, (Fintype.card V - t).choose (h-t) := by
      refine sum_le_sum fun D hd => card_image_le.trans ?_
      rw [card_powersetCard,card_sdiff_of_subset (subset_univ D),card_univ,
        (mem_powersetCard.mp hd).2]
    _ = _ := by simp [card_powersetCard,ha]

/-- A union bound on a common t-subset, using the without-replacement ratio. -/
lemma meet_ratio [Nonempty V] {A : Finset V} (ha : A.card = h) (ht : t ≤ h) :
    ((((powersetCard h (univ : Finset V)).filter fun B => (A ∩ B).card = t).card):ℝ) ≤
      ((Fintype.card V).choose h:ℝ) * ((h:ℝ)^2 / Fintype.card V)^t := by
  let n := Fintype.card V
  have hh : h ≤ n := ha ▸ card_le_univ A
  have hp : (0:ℝ) < n := by exact_mod_cast (Fintype.card_pos (α := V))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp t)]
  norm_cast
  refine (Nat.mul_le_mul_right (n^t) (meet_card (t := t) ha)).trans ?_
  rw [mul_assoc]
  refine (Nat.mul_le_mul (Nat.choose_le_pow h t) (ratio ht hh)).trans ?_
  rw [pow_right_comm, sq]
  exact le_of_eq (by ring)

end Ramsey.Unary.Pairs
