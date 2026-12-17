module
public import Ramsey.Critical.Challenge

/-! # A homogeneous subset of logarithmic size in every graph -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}

variable {X : Type} [DecidableEq X] {c : Bool} {S T : Finset X} {v : X}
  {g : BitsGraph X} {r : ℕ}

def HSet (g : BitsGraph X) (S : Finset X) (c : Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → edge g x y = c

def Contains (g : BitsGraph X) (S : Finset X) (c : Bool) (r : ℕ) : Prop :=
  ∃ T ⊆ S, r ≤ T.card ∧ HSet g T c

namespace Contains

omit [DecidableEq X] in
theorem single (g : BitsGraph X) (c : Bool) (h : 1 ≤ S.card) : Contains g S c 1 := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp [HSet]⟩

omit [DecidableEq X] in
theorem grow (ht : T ⊆ S) (h : Contains g T c r) : Contains g S c r := by
  obtain ⟨U,hu,hc,he⟩ := h
  exact ⟨U,hu.trans ht,hc,he⟩

theorem extend (ht : T ⊆ S.erase v) (hv : v ∈ S) (hc : ∀ u ∈ T, edge g v u = c)
    (h : Contains g T c r) : Contains g S c (r+1) := by
  obtain ⟨U,hu,hr,he⟩ := h
  have hn : v ∉ U := fun h => notMem_erase _ _ (ht (hu h))
  refine ⟨insert v U,insert_subset hv ((hu.trans ht).trans (erase_subset _ _)),
    by rw [card_insert_of_notMem hn]; omega,?_⟩
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl | hxU
  · exact hc _ (hu ((mem_insert.mp hy).resolve_left hne.symm))
  rcases mem_insert.mp hy with rfl | hy
  · exact (show edge g x y = edge g y x from Bool.xor_comm _ _).trans (hc _ (hu hxU))
  exact he x hxU y hy hne

theorem dichotomy (g : BitsGraph X) (a b : ℕ) (h : 2^(a+b) ≤ S.card) :
    Contains g S false (a+1) ∨ Contains g S true (b+1) := by
  induction a generalizing b S with
  | zero => exact .inl (single g false ((by positivity : 0 < (2:ℕ)^(0+b)).trans_le h))
  | succ a ia =>
    induction b generalizing S with
    | zero => exact .inr (single g true ((by positivity : 0 < (2:ℕ)^(a+1+0)).trans_le h))
    | succ b ib =>
      rw [show a+1+(b+1) = (a+(b+1))+1 by omega,pow_succ] at h
      obtain ⟨v,hv⟩ := card_pos.mp ((by positivity : 0 < (2:ℕ)^(a+(b+1))*2).trans_le h)
      let L := (S.erase v).filter fun u => edge g v u = false
      let R := (S.erase v).filter fun u => ¬ edge g v u = false
      have e : L.card + R.card = S.card - 1 :=
        (card_filter_add_card_filter_not _).trans (card_erase_of_mem hv)
      have hl : L ⊆ S.erase v := filter_subset _ _
      have hr : R ⊆ S.erase v := filter_subset _ _
      by_cases l : 2^(a+(b+1)) ≤ L.card
      · rcases ia _ l with ha | hb
        · exact .inl (extend hl hv (fun u hu => (mem_filter.mp hu).2) ha)
        exact .inr (grow (hl.trans (erase_subset _ _)) hb)
      have r : 2^(a+1+b) ≤ R.card := by rw [show a+1+b = a+(b+1) by omega]; omega
      rcases ib r with ha | hb
      · exact .inl (grow (hr.trans (erase_subset _ _)) ha)
      exact .inr (extend hr hv (fun u hu => by simpa using (mem_filter.mp hu).2) hb)

end Contains

theorem homogeneous {m : ℕ} (g : RG m) :
    ∃ c R, m/2+1 ≤ R.card ∧ HSet g R c := by
  have hc : (univ : Finset (Vert m)).card = 2^m := by simp [Vert]
  have h : 2^(m/2+m/2) ≤ (univ : Finset (Vert m)).card := by
    rw [hc]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rcases Contains.dichotomy g _ _ h with ⟨R,_,hr,he⟩|⟨R,_,hr,he⟩
  · exact ⟨false,R,hr,he⟩
  exact ⟨true,R,hr,he⟩

end Ramsey.Critical
