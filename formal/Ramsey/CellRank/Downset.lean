module
public import Ramsey.CellRank.Profile
public import Ramsey.CellRank.Standard

/-! # Punctured rank bound by splitting a lower family -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag

variable {n : ℕ} {A : Finset (Finset (Fin n))}

def deletion (i : Fin n) (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  A.filter fun S => i ∉ S

def link (i : Fin n) (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (deletion i A).filter fun S => insert i S ∈ A

theorem deletion_lower (ha : IsLowerSet (A : Set (Finset (Fin n)))) (i : Fin n) :
    IsLowerSet (deletion i A : Set (Finset (Fin n))) := by
  intro S U hsub h
  obtain ⟨hs,hi⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨ha hsub hs,fun hu => hi (hsub hu)⟩

theorem link_lower (ha : IsLowerSet (A : Set (Finset (Fin n)))) (i : Fin n) :
    IsLowerSet (link i A : Set (Finset (Fin n))) := by
  intro S U hsub h
  obtain ⟨hs,hi⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨deletion_lower ha i hsub hs,ha (insert_subset_insert i hsub) hi⟩

theorem link_subset (i : Fin n) (A : Finset (Finset (Fin n))) :
    link i A ⊆ deletion i A := filter_subset _ _

theorem erase_mem_link (ha : IsLowerSet (A : Set (Finset (Fin n))))
    {S : Finset (Fin n)} {i : Fin n} (hs : S ∈ A) (hi : i ∈ S) : S.erase i ∈ link i A := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha (erase_subset _ _) hs,notMem_erase _ _⟩,?_⟩
  rwa [insert_erase hi]

theorem through_split (ha : IsLowerSet (A : Set (Finset (Fin n)))) (i : Fin n) (d : ℕ) :
    (through (d+1) A).card =
      (through (d+1) (deletion i A)).card + (through d (link i A)).card := by
  have hdel : ((through (d+1) A).filter fun S => i ∉ S) = through (d+1) (deletion i A) := by
    ext S
    simp only [through,deletion,mem_filter]
    tauto
  have hlink : ((through (d+1) A).filter fun S => i ∈ S).card = (through d (link i A)).card := by
    refine card_bij (fun S _ => S.erase i) ?_ ?_ ?_
    · intro S hs
      obtain ⟨hs',hi⟩ := mem_filter.mp hs
      obtain ⟨hs'',hc⟩ := mem_filter.mp hs'
      have := card_erase_add_one hi
      exact mem_filter.mpr ⟨erase_mem_link ha hs'' hi,by omega⟩
    · intro S hs U hu he
      have hi : i ∈ S := (mem_filter.mp hs).2
      have hj : i ∈ U := (mem_filter.mp hu).2
      exact (insert_erase hi).symm.trans ((congrArg (insert i) he).trans (insert_erase hj))
    · intro S hs
      obtain ⟨hs',hc⟩ := mem_filter.mp hs
      obtain ⟨hs'',hi⟩ := mem_filter.mp hs'
      have hn : i ∉ S := (mem_filter.mp hs'').2
      refine ⟨insert i S,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,mem_insert_self _ _⟩,erase_insert hn⟩
      rw [card_insert_of_notMem hn]
      exact Nat.succ_le_succ hc
  rw [← hdel,← hlink]
  symm
  rw [add_comm]
  exact card_filter_add_card_filter_not (fun S => i ∈ S)

theorem through_all {d : ℕ} (h : n ≤ d) (A : Finset (Finset (Fin n))) : through d A = A := by
  apply filter_true_of_mem
  intro S _
  exact (card_le_univ S).trans (by simpa using h)

theorem card_split (ha : IsLowerSet (A : Set (Finset (Fin n)))) (i : Fin n) :
    A.card = (deletion i A).card + (link i A).card := by
  simpa only [through_all (Nat.le_succ n),through_all (le_refl n)] using through_split ha i n

theorem lower_nonempty (ha : IsLowerSet (A : Set (Finset (Fin n)))) (h : A.Nonempty) (d : ℕ) :
    (1 : ℚ) ≤ (through d A).card := by
  obtain ⟨S,hs⟩ := h
  have h₀ : ∅ ∈ A := ha (empty_subset S) hs
  have hc : 1 ≤ (through d A).card :=
    card_pos.mpr ⟨∅,mem_filter.mpr ⟨h₀,by simp⟩⟩
  exact_mod_cast hc

theorem deletion_ssubset {S : Finset (Fin n)} {i : Fin n} (hs : S ∈ A) (hi : i ∈ S) :
    deletion i A ⊂ A :=
  ⟨filter_subset _ _,fun h => (mem_filter.mp (h hs)).2 hi⟩

/-- Splitting on a coordinate of a nonempty face gives subfamilies
of sizes a and b with b ≤ a, and costs one degree on the link. -/
theorem lower_profile (ha : IsLowerSet (A : Set (Finset (Fin n)))) (d : ℕ) :
    profile d A.card ≤ (through d A).card := by
  induction A using Finset.strongInductionOn generalizing d with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · simp [profile_empty,through]
    cases d with
    | zero =>
      rw [profile_zero_degree (card_pos.mpr hne)]
      exact lower_nonempty ha hne _
    | succ d =>
      by_cases h : ∃ S ∈ A, ∃ i, i ∈ S
      · obtain ⟨S,hs,i,hi⟩ := h
        have hdel := deletion_ssubset hs hi
        have hlink : link i A ⊂ A :=
          ⟨(link_subset i A).trans hdel.1,fun e => hdel.2 (e.trans (link_subset i A))⟩
        rw [through_split ha i d,card_split ha i,Nat.cast_add]
        exact (profile_split d (card_le_card (link_subset i A))).trans
          (add_le_add (ih _ hdel (deletion_lower ha i) (d+1))
            (ih _ hlink (link_lower ha i) d))
      · have hsub : A ⊆ {∅} := by
          intro S hs
          rw [mem_singleton,eq_empty_iff_forall_notMem]
          exact fun i hi => h ⟨S,hs,i,hi⟩
        have hc : A.card = 1 := Nat.le_antisymm
          ((card_le_card hsub).trans_eq (card_singleton _)) (card_pos.mpr hne)
        rw [hc,profile_one]
        exact lower_nonempty ha hne _

theorem lower_volume (ha : IsLowerSet (A : Set (Finset (Fin n))))
    (d : ℕ) {s : ℕ} (h : A.card ≤ 2^s) :
    volume s d * A.card ≤ 2^s * (through d A).card := by
  have hc := (profile_ratio d h).trans
    (mul_le_mul_of_nonneg_left (lower_profile ha d) (by positivity))
  rw [profile_pow] at hc
  exact_mod_cast hc

end Ramsey.CellRank
