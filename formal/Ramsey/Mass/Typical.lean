module
public import Ramsey.Mass.Random
public import Ramsey.Mass.Intrinsic
public import Ramsey.Local.Sharp

@[expose] public section

/-! # Both colors are correctable, simultaneously with short proof trees -/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Finset
namespace Ramsey.Mass

variable {m : ℕ}

theorem embeddings (hm : 65536 ≤ m) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬∀ u : Equiv.Perm (Vert m), Embeds m (reindex u G))) ≤
      2*(1/2:ℝ)^m := by
  apply all_embeddings hm
  intro c
  let _ := (Fintype.equivFin (Vert m)).linearOrder
  have hv : Fintype.card (Vert m) = 2^m := by simp [Vert]
  refine le_trans (pseudo_failure (Vert m) c (steps_pos m) (tol_pos m) ?_) ?_
  · rw [hv,Nat.cast_pow,Nat.cast_ofNat]
    exact room hm
  · rw [hv,Nat.cast_pow,Nat.cast_ofNat]
    exact failure hm

theorem joint (hm : 65536 ≤ m) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬∀ u : Equiv.Perm (Vert m),
      Embeds m (reindex u G) ∧ Local.Sharp m (reindex u G))) ≤ 4*(1/2:ℝ)^m := by
  have h := add_le_add (embeddings hm) (Local.sharp_typical (by omega : 64 ≤ m))
  rw [← expect_add_distrib] at h
  refine le_trans (expect_le_expect fun G _ => ?_) (h.trans ?_)
  · unfold flag
    split_ifs <;> norm_num1
    grind
  · linarith

end Ramsey.Mass
