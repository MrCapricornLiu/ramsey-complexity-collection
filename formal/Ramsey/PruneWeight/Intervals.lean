module
public import Ramsey.PruneWeight.Greedy

/-! # Signed sums over intervals of edge sets -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneWeight
open Signed Prune

variable {r n t : ℕ} {P U G M : Finset (Edge r)} {ω : Bits r n} {f : Side r n → ℝ}

abbrev Family (r : ℕ) := Finset (Finset (Edge r))

def term (ω : Bits r n) (X : Side r n) (G : Finset (Edge r)) :=
  ∏ e ∈ G, rowSign ω e X

def weight (ω : Bits r n) (A : Family r) (X : Side r n) := ∑ G ∈ A, term ω X G

def mass (ω : Bits r n) (f : Side r n → ℝ) (A : Family r) :=
  𝔼 X, f X * weight ω A X

theorem mass_empty (ω : Bits r n) (f : Side r n → ℝ) : mass ω f ∅ = 0 := by
  simp [mass,weight]

theorem mass_partition {ι : Type} [DecidableEq ι]
    (ω : Bits r n) (f : Side r n → ℝ) (A : Family r) (key : Finset (Edge r) → ι)
    {J : Finset ι} (h : ∀ G ∈ A, key G ∈ J) :
    mass ω f A = ∑ j ∈ J, mass ω f (A.filter fun G => key G = j) := by
  unfold mass weight
  rw [← expect_sum_comm]
  refine expect_congr rfl fun X _ => ?_
  rw [← mul_sum,sum_fiberwise_of_maps_to h]

theorem mem_interval : G ∈ Finset.Icc P U ↔ P ⊆ G ∧ G ⊆ U :=
  Finset.mem_Icc

theorem weight_interval (ω : Bits r n) (h : P ⊆ U) (X : Side r n) :
    weight ω (Finset.Icc P U) X = blend ω P (U \ P) X := by
  rw [weight,blend,prod_one_add,mul_sum]
  refine sum_bij (fun G _ => G \ P) ?_ ?_ ?_ ?_
  · intro G hG
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_interval.mp hG).2 Subset.rfl)
  · intro G hG H hH he
    exact (union_sdiff_of_subset (mem_interval.mp hG).1).symm.trans
      ((congrArg (fun B => P ∪ B) he).trans (union_sdiff_of_subset (mem_interval.mp hH).1))
  · intro A hA
    have ha := mem_powerset.mp hA
    have hd : Disjoint P A := disjoint_sdiff.mono_right ha
    have hs : A ⊆ U := ha.trans sdiff_subset
    exact ⟨P ∪ A,mem_interval.mpr ⟨subset_union_left,union_subset h hs⟩,
      union_sdiff_cancel_left hd⟩
  · intro G hG
    have hp := (mem_interval.mp hG).1
    rw [term,← prod_union disjoint_sdiff,union_sdiff_of_subset hp]

/-- Every nonempty subinterval of a fixed greedy class keeps the
whole matching and has only covered edges free. -/
theorem legal_interval (hm : Packing M) (hm₁ : 1 ≤ M.card) (hmt : M.card ≤ t)
    (hmp : M ⊆ P) (hpu : P ⊆ U) (hu : U ⊆ allowed M) :
    Legal t P (U \ P) M := by
  have hs : U ⊆ edges r := hu.trans (allowed_sub _)
  refine ⟨hpu.trans hs,sdiff_subset.trans hs,disjoint_sdiff,hmp,hm,hm₁,hmt,?_⟩
  intro e he
  obtain ⟨he',hn⟩ := mem_sdiff.mp he
  have hb := (mem_filter.mp (hu he')).2
  exact (hb.resolve_left (fun h => hn (hmp h))).cover

theorem low_interval (hf : Low ω t f) (hm : Packing M) (hm₁ : 1 ≤ M.card)
    (hmt : M.card ≤ t) (hmp : M ⊆ P) (hpu : P ⊆ U) (hu : U ⊆ allowed M) :
    |mass ω f (Finset.Icc P U)| ≤ (1/2:ℝ)^(48*t*M.card) := by
  unfold mass
  simp_rw [weight_interval ω hpu]
  exact hf _ _ _ (legal_interval hm hm₁ hmt hmp hpu hu)

theorem partition_bound {ι : Type} [DecidableEq ι] {A : Family r} {J : Finset ι}
    (key : Finset (Edge r) → ι) (h : ∀ G ∈ A, key G ∈ J)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (bound : ∀ j ∈ J, (A.filter fun G => key G = j).Nonempty →
      |mass ω f (A.filter fun G => key G = j)| ≤ δ) :
    |mass ω f A| ≤ J.card * δ := by
  rw [mass_partition ω f A key h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ J, δ := by
      refine sum_le_sum fun j hj => ?_
      rcases (A.filter fun G => key G = j).eq_empty_or_nonempty with he|hne
      · rw [he,mass_empty,abs_zero]
        exact hδ
      · exact bound j hj hne
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Ramsey.PruneWeight
