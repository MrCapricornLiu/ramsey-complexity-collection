module
public import Ramsey.Transversal.Asymptotic
public import Ramsey.Transversal.Count
public import Ramsey.Transversal.Dense
public import Ramsey.Transversal.Fill
public import Ramsey.Transversal.Order
public import Ramsey.Transversal.Reserve
public import Ramsey.Transversal.Reservoir
public import Ramsey.Transversal.Sampling
public import Ramsey.Transversal.Step

/-! # Simultaneous counting on lists in a polynomially larger graph

Every pair can select its two embeddings and its sign after the graph is
known. A single reservoir event works for all these selections.
-/

@[expose] public section
noncomputable section
open Real Finset Filter
open scoped Classical BigOperators
namespace Ramsey.Transversal

theorem plentiful_on_tests {V W : Type} [Fintype V] [Nonempty V]
    {K T : ℕ} {b η c L κ u δ ρ U : ℝ} {g : BitsGraph W} (hc : 0 ≤ c)
    (hE : ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card V:ℝ)^b →
      Enough (Fintype.card V) k K T η c L κ u δ ρ U)
    (ht : ∀ s, UniformTests (reservoir g s) K T δ) : PlentifulIn V g b η c := by
  intro I _ _ hk D ha hd
  exact DenseProof.count_in fill order (sampling_of_all reserve_bound score_count one_step)
    hc (hE _ Fintype.card_pos hk) ht ha hd

/-- The position exponent is uniform in the fixed ambient exponent p.
Only the starting list length needs to depend on p. -/
theorem ambient_dense_uniform (η c : ℝ) (hη : 0 < η) (hη' : η < 1) (hc : 0 ≤ c)
    (hc' : c < threshold η) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ (V W : Type) [Fintype V] [Fintype W], Fintype.card V = n →
        n ≤ Fintype.card W → Fintype.card W ≤ n^p →
        (𝔼 g : BitsGraph W, flag (¬ PlentifulIn V g b η c)) ≤ 1/(n:ℝ) := by
  obtain ⟨b, hb, h⟩ := wide_asymptotic η c hη hη' hc hc'
  refine ⟨b, hb, fun p => ?_⟩
  filter_upwards [h p, eventually_ge_atTop 1] with n hparam hn
  intro V W _ _ hV hw hw'
  subst n
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨K, T, L, κ, u, δ, ρ, U, hfail, hE⟩ := hparam
  have E := hE 1 le_rfl (by
    rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast hn) hb.le)
  refine DenseProof.transfer reservoir_bound (fun g : BitsGraph W => PlentifulIn V g b η c)
    E hw (hfail _ hw hw') ?_
  exact fun _ ht => plentiful_on_tests hc hE ht

theorem ambient_dense : AmbientDenseGoal := by
  intro p η c hη hη' hc hc'
  obtain ⟨b, hb, h⟩ := ambient_dense_uniform η c hη hη' hc hc'
  exact ⟨b, hb, h p⟩

end Ramsey.Transversal
