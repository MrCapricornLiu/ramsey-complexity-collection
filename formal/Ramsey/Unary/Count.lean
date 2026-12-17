module
public import Ramsey.Unary.Model

@[expose] public section
/-! # From vertex counting to position variables

Substitute the sum of column v for each vertex variable Y_v. The inputs
require only linear combinations of position inputs. A multiplication by
Y_v uses the same translated operand once per position. Each surviving
monomial comes from a source monomial with the same vertex support.
-/

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Unary

variable {V F : Type}

section
variable [Fintype V] [Field F]

/-- Unpositioned clique equations, with the cardinality equation interpreted
in F. Charge only clique supports of size q in multiplication operands.
Each variable in the support is counted once regardless of its exponent. -/
inductive CountProves (R : V → V → Prop) (k q : ℕ)
    (C : Finset (Finset V)) : MvPolynomial V F → Prop
  | boolean (v : V) : CountProves R k q C (X v ^ 2 - X v)
  | count : CountProves R k q C ((∑ v : V, X v) - (k : MvPolynomial V F))
  | forbidden {u v : V} (hne : u ≠ v) (hr : ¬ R u v) :
      CountProves R k q C (X u * X v)
  | linear {p t} (a b : F) (hp : CountProves R k q C p) (ht : CountProves R k q C t) :
      CountProves R k q C (a • p + b • t)
  | times {p} (v : V) (hp : CountProves R k q C p)
      (pay : ∀ e ∈ p.support, (∀ u ∈ e.support, ∀ w ∈ e.support, u ≠ w → R u w) →
        e.support.card = q → e.support ∈ C) :
      CountProves R k q C (X v * p)

end

section

variable [Field F] {R : V → V → Prop} {k q : ℕ} {C : Finset (Finset V)}

private def column (k : ℕ) (v : V) : MvPolynomial (Fin k × V) F :=
  ∑ i : Fin k, X (i,v)

/-- One more copy of a vertex variable inserts the same vertex on both
sides, even if this vertex was already present. -/
private lemma column_monomial (e : V →₀ ℕ) (a : F) :
    ∀ d ∈ (bind₁ (column k) (monomial e a)).support, vset d = e.support := by
  induction e using Finsupp.induction with
  | zero =>
    intro d hd
    rw [monomial_zero', bind₁_C_right, ← monomial_zero'] at hd
    have he : d = 0 := mem_singleton.mp (support_monomial_subset hd)
    simp [he, vset]
  | single_add v n e _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n step =>
      rw [Nat.add_comm n 1, Finsupp.single_add, add_assoc]
      intro d hd
      rw [monomial_single_add, pow_one, map_mul, bind₁_X_right, column, sum_mul] at hd
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp (MvPolynomial.support_sum hd)
      rw [support_X_mul] at hi
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hi
      change vset (Finsupp.single (i,v) 1 + b) = _
      have hs : vset (Finsupp.single (i,v) 1 + b) = insert v (vset b) := by
        simp [vset, Finsupp.support_add_eq_union]
      rw [hs, step b hb, Finsupp.support_add_eq_union (f1 := Finsupp.single v 1)]
      simp

private lemma column_support {p : MvPolynomial V F} {d : (Fin k × V) →₀ ℕ}
    (hd : d ∈ (bind₁ (column k) p).support) :
    ∃ e ∈ p.support, vset d = e.support := by
  rw [p.as_sum, map_sum] at hd
  obtain ⟨e, he, h⟩ := mem_biUnion.mp (MvPolynomial.support_sum hd)
  exact ⟨e, he, column_monomial e _ d h⟩

private lemma valid_clique {ι : Type} {d : (ι × V) →₀ ℕ}
    (h : valid R (fun (_ : ι) (_ : V) => True) d) :
    ∀ u ∈ vset d, ∀ v ∈ vset d, u ≠ v → R u v := by
  obtain ⟨x, hx, ha⟩ := h
  intro u hu v hv hne
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
  rw [← ha z hz, ← ha w hw] at hne ⊢
  exact hx.2 _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hw)
    (fun hzw => hne (congrArg x hzw))

variable [Fintype V]

/-- Include zero so that a translated line can be dropped even when
there are no position inputs (k = 0). -/
private def lines (R : V → V → Prop) (k q : ℕ) (C : Finset (Finset V)) :
    Submodule F (MvPolynomial (Fin k × V) F) where
  carrier := {p | p = 0 ∨ Proves R (fun (_ : Fin k) (_ : V) => True) q C p}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro p t hp ht
    rcases hp with rfl | hp
    · rwa [zero_add]
    rcases ht with rfl | ht
    · rw [add_zero]
      exact Or.inr hp
    exact Or.inr (by simpa using Proves.linear 1 1 hp ht)
  smul_mem' := by
    intro a p hp
    rcases hp with rfl | hp
    · exact Or.inl (smul_zero a)
    exact Or.inr (by simpa using Proves.linear a 0 hp hp)

private lemma column_boolean (hirr : ∀ v, ¬ R v v) (v : V) :
    (column k v ^ 2 - column k v : MvPolynomial (Fin k × V) F) ∈ lines R k q C := by
  rw [pow_two, column, sum_mul, ← sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_sum, ← sum_erase_add _ _ (mem_univ i), add_sub_assoc]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j hj => ?_) ?_
  · exact Or.inr (.input (.forbidden (ne_of_mem_erase hj).symm (hirr v)))
  · rw [← pow_two]
    exact Or.inr (.input (.boolean _))

private lemma column_count :
    ((∑ v : V, column k v) - (k : MvPolynomial (Fin k × V) F)) ∈ lines R k q C := by
  have he : (∑ i : Fin k, (1 : MvPolynomial (Fin k × V) F)) = k := by simp
  unfold column
  rw [sum_comm, ← he, ← sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => Or.inr (.input (.row i))

private lemma column_forbidden {u v : V} (hne : u ≠ v) (hr : ¬ R u v) :
    (column k u * column k v : MvPolynomial (Fin k × V) F) ∈ lines R k q C := by
  unfold column
  rw [sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hij : i = j
  · subst j
    exact Or.inr (.input (.single _ hne))
  exact Or.inr (.input (.forbidden hij hr))

private lemma translate_line (hirr : ∀ v, ¬ R v v)
    {p : MvPolynomial V F} (h : CountProves R k q C p) :
    bind₁ (column k) p ∈ lines R k q C := by
  induction h with
  | boolean v =>
    rw [map_sub, map_pow, bind₁_X_right]
    exact column_boolean hirr v
  | count =>
    simp only [map_sub, map_sum, bind₁_X_right, map_natCast]
    exact column_count
  | forbidden hne hr =>
    rw [map_mul, bind₁_X_right, bind₁_X_right]
    exact column_forbidden hne hr
  | linear a b _ _ ih it =>
    rw [map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a ih) (Submodule.smul_mem _ b it)
  | @times p v _ pay ih =>
    rw [map_mul, bind₁_X_right]
    rcases ih with he | hp
    · rw [he, mul_zero]
      exact Submodule.zero_mem _
    rw [column, sum_mul]
    refine Submodule.sum_mem _ fun i _ => Or.inr (.times (i,v) hp ?_)
    intro d hd hv hq
    obtain ⟨e, he, hs⟩ := column_support hd
    have hc := valid_clique hv
    rw [hs] at hc hq ⊢
    exact pay e he hc hq

end

/-- A counting refutation transfers to the position system over the same
field without enlarging the allowed family C, even at zero positions. -/
theorem count_to_positions [Fintype V] [Field F] {R : V → V → Prop} {k q : ℕ}
    {C : Finset (Finset V)} (hirr : ∀ v, ¬ R v v)
    (h : CountProves R k q C (1 : MvPolynomial V F)) :
    Proves R (fun (_ : Fin k) (_ : V) => True) q C (1 : MvPolynomial (Fin k × V) F) := by
  have ht := translate_line hirr h
  rw [map_one] at ht
  exact Or.resolve_left ht one_ne_zero

end Ramsey.Unary
