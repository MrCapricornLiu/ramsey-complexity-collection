module
public import Ramsey.ExpansionGraph.Count

/-! # Existence with expansion radius one two-hundred-fifty-sixth of the holes -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
namespace Ramsey.ExpansionGraph

section
variable {P H : Type} [Fintype P] [Fintype H]

/-- Count pairs of sets indexed by their left size. Each left vertex
chooses its sixteen ports independently, with replacement. -/
def witnesses (E : P → Fin 16 → H) (a : ℕ) : ℝ :=
  ∑ A ∈ (univ : Finset P).powersetCard a,
    ∑ B ∈ (univ : Finset H).powersetCard (9*a), ind (Inside E A B)

def violations (E : P → Fin 16 → H) (R : ℕ) : ℝ :=
  ∑ i ∈ range R, witnesses E (i+1)

theorem witnesses_nn (E : P → Fin 16 → H) (a : ℕ) : 0 ≤ witnesses E a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nn _

theorem witnesses_mean [Nonempty H] (a : ℕ) :
    (𝔼 E : P → Fin 16 → H, witnesses E a) =
      ((Fintype.card P).choose a : ℝ) * ((Fintype.card H).choose (9*a) : ℝ) *
        (((9*a:ℕ):ℝ)/(Fintype.card H:ℝ))^(16*a) := by
  have he (A : Finset P) (ha : A ∈ (univ : Finset P).powersetCard a)
      (B : Finset H) (hb : B ∈ (univ : Finset H).powersetCard (9*a)) :
      (𝔼 E : P → Fin 16 → H, ind (Inside E A B)) =
        (((9*a:ℕ):ℝ)/(Fintype.card H:ℝ))^(16*a) := by
    rw [uniform_inside,(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2]
  simp only [witnesses,expect_sum_comm]
  rw [sum_congr rfl (fun A ha => sum_congr rfl (he A ha))]
  simp only [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,mul_assoc]

theorem violations_mean [Nonempty H] (hk : Fintype.card P ≤ 48*Fintype.card H)
    {R : ℕ} (hr : 256*R ≤ Fintype.card H) :
    (𝔼 E : P → Fin 16 → H, violations E R) < 1 := by
  simp only [violations,expect_sum_comm,witnesses_mean]
  exact lt_of_le_of_lt (sum_le_sum fun i hi =>
    union_term hk (Nat.succ_pos i) ((Nat.mul_le_mul_left 256 (mem_range.mp hi)).trans hr))
    (total_terms R)

end

section
variable {P H : Type} [Fintype P] [Fintype H]

theorem expansion_of_small {E : P → Fin 16 → H} {R : ℕ} (hr : 256*R ≤ Fintype.card H)
    (he : violations E R < 1) : Expand E R := by
  intro A ha
  by_contra! hf
  have hpos : 1 ≤ A.card := by omega
  obtain ⟨B,hb,hi⟩ := small_union ((Nat.mul_le_mul_left 256 ha).trans hr) hf
  have hw : 1 ≤ witnesses E A.card := by
    have hA : A ∈ (univ : Finset P).powersetCard A.card :=
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
    unfold witnesses
    apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => ind_nn _) hA)
    apply le_trans _ (single_le_sum (fun _ _ => ind_nn _) hb)
    exact (ind_true hi).ge
  have hr' : A.card-1 ∈ range R := mem_range.mpr (by omega)
  have hh := single_le_sum (fun i _ => witnesses_nn E (i+1)) hr'
  rw [Nat.sub_add_cancel hpos] at hh
  exact he.not_ge (hw.trans hh)

theorem exists_expand [Nonempty H] (hk : Fintype.card P ≤ 48*Fintype.card H) :
    ∃ E : P → Fin 16 → H, Expand E (Fintype.card H / 256) := by
  have hr := Nat.mul_div_le (Fintype.card H) 256
  have hv := violations_mean hk hr
  by_contra! hn
  apply hv.not_ge
  exact le_expect univ_nonempty fun E _ => le_of_not_gt fun he =>
    hn E (expansion_of_small hr he)

theorem result : Goal := by
  refine ⟨256,by decide,?_⟩
  filter_upwards [eventually_ge_atTop 1] with c hc
  intro P H _ _ hcard hk
  have : Nonempty H := Fintype.card_pos_iff.mp (by omega)
  rw [← hcard] at hk ⊢
  exact exists_expand hk

end



end Ramsey.ExpansionGraph
