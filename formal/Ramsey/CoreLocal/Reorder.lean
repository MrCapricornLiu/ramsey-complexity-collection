module
public import Ramsey.CoreLocal.Front
public import Ramsey.CoreLocal.Heavy
public import Ramsey.CoreLocal.RestrictCycles

/-! # Effect of moving exceptional positions on initial loads -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]
  {W B : Table I V} {p q : I → V → ℝ} {π : I → ℕ} {χ M : ℝ}

omit [Fintype I] in
private theorem early_mono (hw : Integral W B) (hp : ProductLaw p)
    {S T : Finset I} (h : S ⊆ T) (j : I) (v : V) :
    early W B p S j v ≤ early W B p T j v :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => sum_nonneg fun u _ =>
    mul_nonneg (hp.nonneg i u) (mark_range hw _ _ _ _).1

omit [Fintype I] in
private theorem early_union (hw : Integral W B) (hp : ProductLaw p)
    {S T Z : Finset I} (h : S ⊆ T ∪ Z) (j : I) (v : V) :
    early W B p S j v ≤ early W B p T j v + 2*Z.card := by
  have h' : S \ T ⊆ Z := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (h hi)).resolve_left hn
  have hu := (early_mono hw hp h' j v).trans (early_range hw hp Z j v).2
  have ht := early_mono hw hp (inter_subset_right (s₁ := S) (s₂ := T)) j v
  have eq : early W B p (S \ T) j v + early W B p (S ∩ T) j v = early W B p S j v := by
    unfold early
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  linarith only [ht,hu,eq]

private theorem early_shift (hw : Integral W B) (hq : ProductLaw q)
    (hχ : 0 ≤ χ) (hχ' : χ < 1) (hd : ∀ i v, q i v ≤ p i v/(1-χ))
    (S : Finset I) (j : I) (v : V) :
    early W B q S j v ≤ early W B p S j v + 2*χ*Fintype.card I := by
  have h := sum_le_sum (s := S) fun i _ =>
    restrict_mean hq hχ hχ' hd i _ (fun u => mark_range hw i j u v)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card:ℝ)] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

theorem initial_reorder (hw : Integral W B) (hq : ProductLaw q)
    (hχ : 0 ≤ χ) (hχ' : χ < 1) (hd : ∀ i v, q i v ≤ p i v/(1-χ)) (hM : 0 ≤ M)
    (hπ : OrderOn univ π) {Z : Finset I} (hZ : (Z.card:ℝ) ≤ χ*Fintype.card I)
    (hgood : ∀ j ∉ Z, ∀ v, 0 < q j v → initial W B p π j v ≤ M) :
    ∃ ρ : I → ℕ, OrderOn univ ρ ∧
      ∀ j v, 0 < q j v → initial W B q ρ j v ≤ M+4*χ*Fintype.card I := by
  obtain ⟨ρ,hρ,hbad,hpre⟩ := front hπ Z
  refine ⟨ρ,hρ,?_⟩
  intro j v hv
  by_cases hj : j ∈ Z
  · refine (early_mono hw hq (hbad j hj) j v).trans ((early_range hw hq Z j v).2.trans ?_)
    linarith only [hM,hZ,Nat.cast_nonneg (α := ℝ) Z.card]
  · refine (early_union hw hq (hpre j) j v).trans ?_
    have h₁ := early_shift hw hq hχ hχ' hd (before π univ j) j v
    have h₂ : early W B p (before π univ j) j v ≤ M := hgood j hj v hv
    linarith only [h₁,h₂,hZ]

end Ramsey.CoreLocal
