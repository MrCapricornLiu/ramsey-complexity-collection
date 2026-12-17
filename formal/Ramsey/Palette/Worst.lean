module
public import Ramsey.Palette.Scale
public import Ramsey.Palette.Trie

@[expose] public section

/-! # The same graph under all permutations of bounded support -/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

/-- The graph and its ordinary coordinate numbering do not depend on L. -/
def baseGraph (m : ℕ) : SimpleGraph (Vert m) :=
  multipart (show partBits m ≤ m from (Nat.log_le_self _ _).trans (Nat.div_le_self _ _))

def witness (m d s : ℕ) : Equiv.Perm (Vert m) :=
  let a := freeBits m d s
  have ha : a ≤ m := (min_le_right _ _).trans (Nat.sub_le _ _)
  exchange (columns (Nat.sub_add_cancel ha)) (packed a d)

theorem witness_involutive (m d s : ℕ) : Involutive (witness m d s) :=
  trade_twice _ _

theorem Range.support (h : Range m d s) : (witness m d s).support.card ≤ 2^s :=
  (support_le _ _).trans (Nat.pow_le_pow_right (by decide) (h.length rfl).2.2.1)

theorem Range.upper (h : Range m d s) (p : Equiv.Perm (Vert m)) (hp : p.support.card ≤ 2^(s+1)) :
    ∃ k ≤ 2^(32*m*(s+1)), Branch.LiteralTree (reindex p (multipart h.fit.1)) ∅ ∅ (3*m*m) k := by
  have := h.move
  exact Branch.sparse_tree (G := reindex p (multipart h.fit.1)) (Fin.castLE h.fit.1) p
    (fun _ _ he hn => hn (funext he)) h.fit.2.1 hp (by omega)
    (h.small.1.trans (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)

/-- Lower bounds for a single, specified numbering. -/
def Lower (G : SimpleGraph (Vert m)) (s : ℕ) : Prop :=
  (∀ k, Branch.Refutation G k → Real.exp ((m:ℝ)*s/2^39) ≤ 2*(k:ℝ)) ∧
  ∀ g : RG m, simple g = G →
    (∀ (F : Type) [Field F] (D : ℕ), PC (cliqueInputs (Positions m) F g) D 1 → m*s ≤ 4096*D) ∧
    ∀ k, Parity.Refutation (Parity.cliqueLeaf g) k →
      Real.exp ((m:ℝ)*s/2^39) ≤ 2*(k:ℝ)

theorem Range.section_test (h : Range m d s) {g : RG m}
    (hg : simple g = reindex (witness m d s) (multipart h.fit.1)) :
    Section (columns (Nat.sub_add_cancel (h.length rfl).2.2.2.2.1))
      (packed (freeBits m d s) d) g :=
  section_of_exchange _ (h.length rfl).2.2.2.1 _ hg

theorem Range.lower (h : Range m d s) :
    Lower (reindex (witness m d s) (multipart h.fit.1)) s := by
  let G := reindex (witness m d s) (multipart h.fit.1)
  let a := freeBits m d s
  have hr := rich_packed_half a d (h.length rfl).1
  obtain ⟨hv,hc,_,ht⟩ := h.tests (a := a) rfl
  obtain ⟨hw,hd,hz,he⟩ := h.affine_params (a := a) rfl
  have aff (g : RG m) (hg : simple g = G) (k : ℕ)
      (π : Parity.Refutation (Parity.cliqueLeaf g) k) :
      Real.exp ((m:ℝ)*s/2^39) ≤ 2*(k:ℝ) :=
    (Real.exp_le_exp.mpr he).trans ((h.section_test hg).affine (hr _) hv hc hw hd
      (by norm_num) (by norm_num) hz π)
  constructor
  · intro k π
    obtain ⟨g,hg⟩ := representative G
    change Branch.Refutation G k at π
    rw [← hg] at π
    exact aff _ hg k (Branch.affineProof _ π)
  · intro g hg
    exact ⟨fun F _ D π => ht.trans (Nat.mul_le_mul_left _ ((h.section_test hg).pc (hr F) hv hc π)),
      aff _ hg⟩

end Ramsey.Palette
