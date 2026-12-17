module
public import Ramsey.Palette.Worst
public import Ramsey.Palette.TreeSize

@[expose] public section

/-! # A sharp support-versus-complexity tradeoff

The same graph is used at every support budget. The hard permutation
is chosen before the field. The upper bound applies to all permutations
within the budget, whether or not they are involutions.
-/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

def Upper (G : SimpleGraph (Vert m)) (s : ℕ) : Prop :=
  Branch.Unsat G ∧
  (∃ k ≤ 2^(32*m*(s+1)), Branch.LiteralTree G ∅ ∅ (3*m*m) k ∧
    ∃ π : Branch.Refutation G k, ∀ j, Branch.LiteralLine G π.line j) ∧
  ∀ g : RG m, simple g = G → ∀ (F : Type) [Field F],
    PC (cliqueInputs (Positions m) F g) (2*m+32*m*(s+1)) 1

/-- Bounds for all labelings obtained by moving at most L names. -/
theorem all_upper {L : ℕ} (hm : 2^23 ≤ m) (hl : 2^(2*partBits m + 1) ≤ L) (hl' : L ≤ 2^m)
    (p : Equiv.Perm (Vert m)) (hp : p.support.card ≤ L) :
    Upper (reindex p (baseGraph m)) (Nat.log 2 L) := by
  have h := Range.of_limit hm hl hl'
  obtain ⟨k,hk,ht⟩ := h.upper p (hp.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le)
  refine ⟨(Branch.noClique_iff_unsat _).mp
      (multipart_noClique h.fit.1 h.fit.2.1 p), ⟨k,hk,ht,ht.refutation⟩, ?_⟩
  intro g hg F _
  change Branch.LiteralTree (reindex p (baseGraph m)) _ _ _ _ at ht
  rw [← hg] at ht
  exact ht.pc_size hk F

theorem original (hm : 2^23 ≤ m) :
    (∃ k ≤ 2^(3*m+1)-1, Branch.LiteralTree (baseGraph m) ∅ ∅ (3*m) k) ∧
    ∀ g : RG m, simple g = baseGraph m → ∀ (F : Type) [Field F],
      PC (cliqueInputs (Positions m) F g) (3*m) 1 := by
  have hd : partBits m ≤ m/8 := Nat.log_le_self _ _
  have hc : 2^partBits m ≤ m/8 := Nat.pow_log_le_self _ (by omega)
  exact baseline _ (by omega) (by omega)

/-- A deterministic family of disjoint swaps realizes both lower bounds.
Both its support and its inverse refer to the same original graph. -/
theorem sensitivity {L : ℕ} (hm : 2^23 ≤ m) (hl : 2^(2*partBits m + 1) ≤ L) (hl' : L ≤ 2^m) :
    let s := Nat.log 2 L
    let p := witness m (partBits m) s
    (∀ u : Equiv.Perm (Vert m), u.support.card ≤ L → Upper (reindex u (baseGraph m)) s) ∧
    Involutive p ∧ p.support.card ≤ L ∧ Lower (reindex p (baseGraph m)) s := by
  have h := Range.of_limit hm hl hl'
  have pos : 0 < L := lt_of_lt_of_le (by positivity) hl
  exact ⟨all_upper hm hl hl', witness_involutive _ _ _,
    h.support.trans (Nat.pow_log_le_self _ pos.ne'), h.lower⟩

end Ramsey.Palette
