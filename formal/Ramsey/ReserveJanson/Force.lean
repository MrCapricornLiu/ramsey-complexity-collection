module
public import Ramsey.ReserveJanson.Goal

/-! # Forcing all bits of one event to be true

The normalized indicator is the density of the forced sample relative to
the original cube. For a decreasing function, averaging against this density
can only decrease its expectation.
-/

@[expose] public section
noncomputable section
open Finset Real Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {B : Type} [DecidableEq B]

def force (S : Finset B) (g : B → Bool) (b : B) : Bool :=
  if b ∈ S then true else g b

def density (S : Finset B) (g : B → Bool) : ℝ :=
  2 ^ S.card * flag (Hit S g)

omit [DecidableEq B] in
theorem density_nonneg (S : Finset B) (g : B → Bool) : 0 ≤ density S g := by
  unfold density flag
  split <;> positivity

theorem le_force (S : Finset B) (g : B → Bool) : g ≤ force S g := by
  intro b
  change g b ≤ (if b ∈ S then true else g b)
  split
  · exact Bool.le_true _
  exact le_rfl

theorem force_hit_iff (S T : Finset B) (g : B → Bool) :
    Hit T (force S g) ↔ Hit (T \ S) g := by
  constructor
  · intro h b hb
    obtain ⟨hbT, hbS⟩ := mem_sdiff.mp hb
    simpa [force, hbS] using h b hbT
  intro h b hb
  by_cases hbS : b ∈ S
  · simp [force, hbS]
  simpa [force, hbS] using h b (mem_sdiff.mpr ⟨hb, hbS⟩)

theorem density_force (S T : Finset B) (g : B → Bool) :
    density T (force S g) = 2 ^ (S ∩ T).card * density (T \ S) g := by
  unfold density
  rw [force_hit_iff, ← mul_assoc, ← pow_add, inter_comm, add_comm,
    card_sdiff_add_card_inter]

/-- The increment vanishes for disjoint bit sets. -/
theorem density_increment (S T : Finset B) (g : B → Bool) :
    density T (force S g) - density T g ≤ cost (S ∩ T).card * density (T \ S) g := by
  rw [density_force]
  by_cases h : (S ∩ T).card = 0
  · have hi : Disjoint S T := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)
    simp [cost, h, sdiff_eq_self_of_disjoint hi.symm]
  rw [cost, ite_eq_right h]
  exact sub_le_self _ (density_nonneg T g)

variable [Fintype B]

private theorem average_update (a : B) (f : (B → Bool) → ℝ) :
    (𝔼 g, f (update g a true)) = 2 * 𝔼 g, flag (g a = true) * f g := by
  let flip (g : B → Bool) := update g a (!g a)
  have hi : Involutive flip := by intro g; simp [flip, update_idem]
  let F (g : B → Bool) := flag (g a = true) * f g
  have he : (𝔼 g, F g) = 𝔼 g, F (flip g) :=
    (Fintype.expect_bijective flip hi.bijective (fun g => F (flip g)) F (fun _ => rfl)).symm
  calc
    _ = 𝔼 g, (F g + F (flip g)) := by
      refine expect_congr rfl fun g _ => ?_
      have h := update_eq_self a g
      cases e : g a <;> rw [e] at h <;> simp [F, flip, flag, e, h]
    _ = _ := by rw [expect_add_distrib, ← he, two_mul]

theorem average_force (S : Finset B) (f : (B → Bool) → ℝ) :
    (𝔼 g, f (force S g)) = 𝔼 g, density S g * f g := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have h (g : B → Bool) : force ∅ g = g := by ext; simp [force]
    simp [density, h, Hit, flag]
  | @insert a S ha ih =>
    have h (g : B → Bool) : force (insert a S) g = force S (update g a true) := by
      funext b
      by_cases hb : b = a
      · subst b; simp [force]
      simp [force, hb]
    calc
      _ = 𝔼 g, f (force S (update g a true)) := by simp only [h]
      _ = 2 * 𝔼 g, flag (g a = true) * f (force S g) :=
        average_update a (fun g => f (force S g))
      _ = 2 * 𝔼 g, flag (force S g a = true) * f (force S g) := by simp [force, ha]
      _ = 2 * 𝔼 g, density S g * (flag (g a = true) * f g) := by
        rw [ih (fun g => flag (g a = true) * f g)]
      _ = _ := by
        rw [mul_expect]
        refine expect_congr rfl fun g _ => ?_
        have hh : Hit (insert a S) g ↔ g a = true ∧ Hit S g := by simp [Hit]
        rw [density, density, card_insert_of_notMem ha, pow_succ, hh]
        by_cases hg : g a = true <;> by_cases hs : Hit S g <;> simp [flag, hg, hs]
        ring

theorem average_density_le (S : Finset B) {f : (B → Bool) → ℝ} (hf : Antitone f) :
    (𝔼 g, density S g * f g) ≤ 𝔼 g, f g := by
  rw [← average_force]
  exact expect_le_expect fun g _ => hf (le_force S g)

end Ramsey.ReserveJanson
