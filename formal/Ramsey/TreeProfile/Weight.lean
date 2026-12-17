module
public import Ramsey.TreeProfile.State

/-! # An integer potential for an adaptive sequence of bit queries -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {m h : ℕ} {s : State m h} {i : Position m} {q : Hole h}

def State.weight (s : State m h) : ℕ :=
  ∏ i ∈ univ \ s.used, (h - (s.denied i).card)

theorem start_weight (m : ℕ) (hh : 0 < h) : (start m hh).weight = h^(3*m) := by
  simp [State.weight,start,Position]

theorem State.weight_bound (hh : 0 < h) (hs : h ≤ s.used.card) :
    s.weight ≤ h^(3*m-h) := by
  calc
    _ ≤ ∏ _i ∈ univ \ s.used, h := prod_le_prod fun _ _ => Nat.sub_le _ _
    _ = h^(3*m-s.used.card) := by
      rw [prod_const,card_sdiff_of_subset (subset_univ _)]
      simp [Position]
    _ ≤ _ := Nat.pow_le_pow_right hh (by omega)

def State.others (s : State m h) (i : Position m) : ℕ :=
  ∏ j ∈ (univ \ s.used).erase i, (h - (s.denied j).card)

theorem State.weight_factor (hi : i ∉ s.used) :
    s.weight = (h - (s.denied i).card) * s.others i :=
  (mul_prod_erase _ _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)).symm

theorem State.weight_commit (hi : i ∉ s.used) (hq : q ∈ s.available i) :
    (State.commit hi hq).weight = s.others i := by
  unfold weight others
  apply prod_congr _ (fun _ _ => rfl)
  ext j
  simp [commit]

theorem State.weight_decline (hi : i ∉ s.used) (hq : q ∈ s.available i)
    (hr : (s.denied i).card + 1 < h) :
    (State.decline hi hq hr).weight = (h - ((s.denied i).card + 1)) * s.others i := by
  have hn : i ∉ (State.decline hi hq hr).used := hi
  rw [State.weight_factor hn]
  congr 1
  · change h - (update s.denied i (insert q (s.denied i)) i).card = _
    rw [update_self,card_insert_of_notMem ((State.free hi _).mp hq).2]
  · refine prod_congr rfl fun j hj => ?_
    have hji := (mem_erase.mp hj).1
    simp [decline,hji]

theorem State.weight_split (hi : i ∉ s.used) (hq : q ∈ s.available i)
    (hr : (s.denied i).card + 1 < h) :
    s.weight = (State.commit hi hq).weight + (State.decline hi hq hr).weight := by
  rw [State.weight_factor hi,State.weight_commit,State.weight_decline,
    show h - (s.denied i).card = 1 + (h - ((s.denied i).card + 1)) by omega,
    add_mul,one_mul]

theorem State.weight_forced (hi : i ∉ s.used) (hq : q ∈ s.available i)
    (hr : ¬ (s.denied i).card + 1 < h) :
    s.weight = (State.commit hi hq).weight := by
  have hs := s.room i hi
  rw [State.weight_factor hi,State.weight_commit,
    show h - (s.denied i).card = 1 by omega,one_mul]

/-- Any query with at most one positive answer splits the weight between
substates following its two answers. A forced answer needs one substate. -/
theorem State.query (s : State m h) (i : Position m) (g : Hole h → Bool)
    (hg : ∀ u v, g u = true → g v = true → u = v) {a b : ℕ}
    (yes : ∀ t : State m h, (∀ v, t.valid v → s.valid v ∧ g (v i) = true) →
      t.weight ≤ a)
    (no : ∀ t : State m h, (∀ v, t.valid v → s.valid v ∧ g (v i) = false) →
      t.weight ≤ b) :
    s.weight ≤ a+b := by
  have fixed (e : Bool) (hf : ∀ v, s.valid v → g (v i) = e) : s.weight ≤ a+b := by
    cases e with
    | false => exact (no s fun v hv => ⟨hv,hf v hv⟩).trans (Nat.le_add_left _ _)
    | true => exact (yes s fun v hv => ⟨hv,hf v hv⟩).trans (Nat.le_add_right _ _)
  by_cases hi : i ∈ s.used
  · exact fixed (g (s.assigned i)) (fun v hv => congrArg g ((State.fixed hi _).mp (hv i)))
  by_cases ht : ∃ q ∈ s.available i, g q = true
  · obtain ⟨q,hq,he⟩ := ht
    have hyes : (State.commit hi hq).weight ≤ a := by
      apply yes
      intro v hv
      obtain ⟨hv',hvq⟩ := State.commit_valid hi hq hv
      exact ⟨hv',by rw [hvq,he]⟩
    by_cases hr : (s.denied i).card + 1 < h
    · rw [State.weight_split hi hq hr]
      refine Nat.add_le_add hyes (no _ ?_)
      intro v hv
      obtain ⟨hv',hne⟩ := State.decline_valid hi hq hr hv
      exact ⟨hv',Bool.eq_false_iff.mpr fun e => hne (hg _ _ e he)⟩
    · rw [State.weight_forced hi hq hr]
      exact hyes.trans (Nat.le_add_right _ _)
  · exact fixed false fun v hv => Bool.eq_false_iff.mpr fun e => ht ⟨_,hv i,e⟩

end Ramsey.TreeProfile
