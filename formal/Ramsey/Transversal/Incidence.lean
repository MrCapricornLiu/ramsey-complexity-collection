module
public import Ramsey.Transversal.UpperGoal
public import Ramsey.Transversal.Patch

/-! # Regular incidence by cyclic translation -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Layer

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d R : ℕ}
  {c ε δ t σ a A : ℝ}

def Regular (P : J → Finset I) (d R : ℕ) : Prop :=
  (∀ i, #(P i) = d) ∧ ∀ f : I → ℝ,
    (∑ i, ∑ j ∈ P i, f j) = R * (d:ℝ) * ∑ j, f j

abbrev New (I : Type) (R : ℕ) := Fin R × I

lemma regular [Nonempty I] (R : ℕ) (hd : d ≤ Fintype.card I) :
    ∃ P : New I R → Finset I, Regular P d R := by
  let k := Fintype.card I
  let e : I ≃ Fin k := Fintype.equivFin I
  let : NeZero k := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨D,_,_,hD⟩ := exists_subsuperset_card_eq
    (empty_subset (univ : Finset (Fin k))) (show #(∅ : Finset (Fin k)) ≤ d by simp)
    (by simpa [k] using hd)
  let f (i : I) := (Equiv.addLeft (e i)).trans e.symm
  let g (z : Fin k) := e.trans ((Equiv.addRight z).trans e.symm)
  refine ⟨fun p => D.map (f p.2).toEmbedding,fun p => by rw [card_map,hD],?_⟩
  intro u
  have h : (∑ i : I, ∑ z ∈ D, u (f i z)) = d * ∑ j, u j := by
    rw [sum_comm]
    have h1 (z) : (∑ i : I, u (f i z)) = ∑ j, u j :=
      Fintype.sum_equiv (g z) _ _ (fun _ => rfl)
    simp only [h1,sum_const,hD,nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [sum_map,Equiv.toEmbedding_apply,h,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_assoc]

def share (B : Finset V) : ℝ := B.card / (Fintype.card V:ℝ)

def hits (B : Finset V) (x : I → V) : Finset I := {i | x i ∈ B}

def mild (H : I → I → V → V → Prop) (x : I → V) :=
  ∀ S : Finset I, load H x S ≤ S.card * bits (Fintype.card V) + bits (Fintype.card V)^2

/-- Add a large new layer. Only new-to-old pairs can receive new tests. -/
def extend (H : I → I → V → V → Prop) (P : J → Finset I) (B C : Finset V) :
    I ⊕ J → I ⊕ J → V → V → Prop
  | .inl i, .inl j => H i j
  | .inr i, .inl j => fun x y => j ∈ P i ∧ x ∈ C ∧ y ∉ B
  | _, _ => fun _ _ => False

variable {P : J → Finset I} {H : I → I → V → V → Prop} {B C : Finset V}

omit [Fintype I] [Fintype J] [Fintype V] in
lemma oriented (h : Oriented H) : Oriented (extend H P B C) := by
  rintro (i|i) (j|j) x y hxy
  · have h₁ := h i j x y hxy
    exact ⟨by simpa using h₁.1, h₁.2⟩
  · exact hxy.elim
  · exact ⟨by simp, fun _ _ => not_false⟩
  · exact hxy.elim

omit [Fintype I] [Fintype J] in
lemma old {x : I ⊕ J → V} (h : mild (extend H P B C) x) :
    mild H (x ∘ Sum.inl) := by
  intro S
  have := h (S.disjSum ∅)
  simpa [load,sum_disjSum,extend,flag] using this

omit [Fintype V] in
lemma hits_sum (x : I → V) (B : Finset V) :
    (∑ j, flag (x j ∈ B)) = ((hits B x).card:ℝ) := by
  have h : ∀ j, flag (x j ∈ B) = (if x j ∈ B then (1:ℝ) else 0) := by
    intro j; by_cases hb : x j ∈ B <;> simp [flag,hb]
  simp_rw [h]
  rw [← sum_filter]
  simp [hits]

omit [Fintype V] in
lemma cross (hp : Regular P d R) (x : I ⊕ J → V) (T : Finset J)
    (hT : ∀ i ∈ T, x (.inr i) ∈ C) :
    d * (T.card:ℝ) - R * (d:ℝ) * (hits B (x ∘ Sum.inl)).card ≤
      load (extend H P B C) x (univ.disjSum T) := by
  let f (j : I) := flag (x (Sum.inl j) ∈ B)
  let g (i j : I ⊕ J) := flag (extend H P B C i j (x i) (x j))
  have hg (i j) : 0 ≤ g i j := (flag_box _).1
  have h1 (i : J) (hi : i ∈ T) :
      d - (∑ j ∈ P i, f j) ≤ ∑ j, g (.inr i) (.inl j) := by
    calc
      _ = ∑ j ∈ P i, (1 - f j) := by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,hp.1]
      _ = ∑ j ∈ P i, g (.inr i) (.inl j) := by
        apply sum_congr rfl
        intro j hj
        by_cases hb : x (.inl j) ∈ B <;> simp [g,f,extend,flag,hT _ hi,hj,hb]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hg _ _
  have h2 : ∑ i ∈ T, ∑ j ∈ P i, f j ≤ R * (d:ℝ) * (hits B (x ∘ Sum.inl)).card := by
    have hsum : (∑ j, f j) = ((hits B (x ∘ Sum.inl)).card:ℝ) := hits_sum _ _
    rw [← hsum,← hp.2 f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun _ _ => (flag_box _).1
  have h3 := sum_le_sum h1
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (d:ℝ)] at h3
  refine ((sub_le_sub_left h2 _).trans h3).trans ?_
  change (∑ i ∈ T, ∑ j, g (.inr i) (.inl j)) ≤
    ∑ i ∈ univ.disjSum T, ∑ j ∈ univ.disjSum T, g i j
  rw [sum_disjSum]
  refine le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => sum_nonneg fun _ _ => hg _ _)) ?_
  apply sum_le_sum
  intro i _
  rw [sum_disjSum]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hg _ _)

end Layer
end Ramsey.Transversal
