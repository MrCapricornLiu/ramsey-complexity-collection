module
public import Ramsey.Palette.Result
public import Ramsey.Palette.LiteralModels
public import Ramsey.Palette.Rate
public import Ramsey.Palette.Sums

@[expose] public section

/-! # The same sparse involution is hard for products and equations -/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

variable {g : RG m} {e : Fin b ⊕ Fin a ≃ Fin m} {σ : Vert a → Vert d}

open Parity
variable {w k l q : ℕ}

theorem Range.sums [Fintype F] (h : Range m d s)
    (hg : simple g = reindex (witness m d s) (multipart h.fit.1))
    (hq : q = Fintype.card F) (hw : 1 ≤ w) (hm : 4*cost q*w ≤ m)
    (π : Blocks.SumProof F (Blocks.starts
      (fixBits (columns (Nat.sub_add_cancel (h.length rfl).2.2.2.2.1)))
      (cliqueInputs (Positions m) F g)) w l n) :
    Real.exp (exponent m s q w) ≤ 4*(l:ℝ) := by
  subst q
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨hr,hc,_⟩ := h.tests rfl
  have hσ := rich_packed_half _ _ (h.length rfl).1 F
  obtain ⟨_,hlo,hhi⟩ := rates hq
  obtain ⟨hl,hd,hj,ht,he⟩ := h.semantic_params rfl hq hw hm
  exact (Real.exp_le_exp.mpr he).trans
    ((h.section_test hg).sum_lower hσ hr hc h.small.2 hw hl hd hj hlo hhi ht π)

def SemanticLower (G : SimpleGraph (Vert m)) (s : ℕ) : Prop :=
  ∀ g : RG m, simple g = G →
    (∀ w, 1 ≤ w → 4*cost 2*w ≤ m → ∀ n, ∀ π : ProductProof (cliqueLeaf g) w n,
      Real.exp (exponent m s 2 w) ≤ 4*(π.used.card:ℝ)) ∧
    ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 1 ≤ k →
      let q := Fintype.card F
      let w := (q-1)*k
      4*cost q*w ≤ m → ∀ n, ResPC (cliqueInputs (Positions m) F g) k n →
        Real.exp (exponent m s q w) ≤ 4*(n:ℝ)

theorem Range.more (h : Range m d s) :
    SemanticLower (reindex (witness m d s) (multipart h.fit.1)) s := by
  intro g hg
  constructor
  · intro w hw hm n π
    obtain ⟨D,_⟩ := π.dictionary
    exact h.sums hg (F := K) (by simp [K]) hw hm (restrictSums _ D)
  · intro F _ _ k hk q w hm n π
    have hq : 2 ≤ q := Fintype.one_lt_card
    exact h.sums hg rfl (show 1 ≤ w from Nat.mul_pos (by omega) hk) hm
      (Blocks.translate (fixBits_pin _) π)

def SemanticUpper (G : SimpleGraph (Vert m)) (s : ℕ) : Prop :=
  ∀ g : RG m, simple g = G → ∃ k ≤ 2^(32*m*(s+1)),
    (∀ w, 1 ≤ w → ∃ π : ProductProof (cliqueLeaf g) w k, π.used.card ≤ k) ∧
    ∀ (F : Type) [Field F] (d : ℕ), 1 ≤ d →
      Nonempty (ResPC (cliqueInputs (Positions m) F g) d k)

theorem more_upper {G : SimpleGraph (Vert m)} (h : Upper G s) :
    SemanticUpper G s := by
  intro g hg
  obtain ⟨k,hk,ht,_⟩ := h.2.1
  rw [← hg] at ht
  exact ⟨k,hk,fun _ hw => ht.products hw,fun F _ _ hd => ht.equations F hd⟩

/-- Joint finite statement, including the witness and its support size. -/
theorem joint {L : ℕ} (hm : 2^23 ≤ m)
    (hl : 2^(2*partBits m + 1) ≤ L) (hl' : L ≤ 2^m) :
    let s := Nat.log 2 L
    let p := witness m (partBits m) s
    (∀ u : Equiv.Perm (Vert m), u.support.card ≤ L →
      Upper (reindex u (baseGraph m)) s ∧ SemanticUpper (reindex u (baseGraph m)) s) ∧
    Involutive p ∧ p.support.card ≤ L ∧ Lower (reindex p (baseGraph m)) s ∧
      SemanticLower (reindex p (baseGraph m)) s := by
  obtain ⟨hu,hi,hc,hlow⟩ := sensitivity hm hl hl'
  exact ⟨fun u h => ⟨hu u h,more_upper (hu u h)⟩,hi,hc,hlow,(Range.of_limit hm hl hl').more⟩

end Ramsey.Palette
