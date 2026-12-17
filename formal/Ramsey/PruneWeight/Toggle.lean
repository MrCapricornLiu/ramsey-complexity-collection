module
public import Ramsey.PruneWeight.Cutoff

/-! # A sign-reversing involution on the interior of the cutoff -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneWeight
open Signed Prune

variable {r n t : ℕ} {e a : Edge r} {G : Finset (Edge r)}
  {ω : Bits r n} {f : Side r n → ℝ}

def switch (e : Edge r) (G : Finset (Edge r)) : Finset (Edge r) :=
  if e ∈ G then G.erase e else insert e G

theorem switch_self : e ∈ switch e G ↔ e ∉ G := by
  by_cases h : e ∈ G <;> simp [switch,h]

theorem switch_other (ha : a ≠ e) : a ∈ switch e G ↔ a ∈ G := by
  by_cases h : e ∈ G <;> simp [switch,h,ha]

theorem switch_ne (e : Edge r) (G : Finset (Edge r)) : switch e G ≠ G := by
  intro h
  have he : e ∈ switch e G ↔ e ∉ G := switch_self
  rw [h] at he
  tauto

theorem switch_twice (e : Edge r) (G : Finset (Edge r)) : switch e (switch e G) = G := by
  ext a
  by_cases ha : a = e
  · subst a
    rw [switch_self,switch_self,not_not]
  · rw [switch_other ha,switch_other ha]

theorem switch_sub (he : e ∈ edges r) (h : G ⊆ edges r) : switch e G ⊆ edges r := by
  intro a ha
  by_cases hh : a = e
  · exact hh.symm ▸ he
  · exact h ((switch_other hh).mp ha)

theorem switch_cancel (ω : Bits r n) (G : Finset (Edge r)) (X : Side r n)
    (hx : rowSign ω e X = -1) :
    term ω X G + term ω X (switch e G) = 0 := by
  by_cases h : e ∈ G
  · rw [switch,ite_eq_left h,term,term,← mul_prod_erase G _ h,hx]
    ring
  · rw [switch,ite_eq_right h,term,term,prod_insert h,hx]
    ring

/-- Orient every boundary edge of the Boolean lattice from the retained
configuration to its discarded partner. -/
def boundary (t : ℕ) (e : Edge r) : Family r :=
  (kept r t).filter fun G => switch e G ∉ kept r t

theorem mem_boundary (he : e ∈ edges r) :
    G ∈ boundary t e ↔ G ⊆ edges r ∧ (matching G).card ≤ t ∧
      t < (matching (switch e G)).card := by
  rw [boundary,mem_filter,mem_kept,mem_kept]
  constructor
  · rintro ⟨⟨hs,hc⟩,hn⟩
    exact ⟨hs,hc,lt_of_not_ge fun h => hn ⟨switch_sub he hs,h⟩⟩
  · rintro ⟨hs,hc,ht⟩
    exact ⟨⟨hs,hc⟩,fun h => ht.not_ge h.2⟩

theorem weight_on_boundary (ω : Bits r n) (t : ℕ) (X : Side r n)
    (hx : rowSign ω e X = -1) :
    weight ω (kept r t) X = weight ω (boundary t e) X := by
  let A := (kept r t).filter fun G => switch e G ∈ kept r t
  have hz : ∑ G ∈ A, term ω X G = 0 := by
    refine sum_involution (fun G _ => switch e G) (fun G _ => switch_cancel ω G X hx)
      (fun G _ _ => switch_ne e G) ?_ (fun G _ => switch_twice _ _)
    intro G hG
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hG
    exact mem_filter.mpr ⟨h₂,by rwa [switch_twice]⟩
  have heq := sum_filter_add_sum_filter_not (kept r t)
    (fun G => switch e G ∈ kept r t) (term ω X)
  exact heq.symm.trans (by rw [hz,zero_add]; rfl)

theorem killed_mass (ω : Bits r n) (t : ℕ)
    (hx : ∀ X, f X ≠ 0 → rowSign ω e X = -1) :
    mass ω f (kept r t) = mass ω f (boundary t e) := by
  unfold mass
  refine expect_congr rfl fun X _ => ?_
  by_cases h : f X = 0
  · rw [h,zero_mul,zero_mul]
  · rw [weight_on_boundary ω t X (hx X h)]

end Ramsey.PruneWeight
