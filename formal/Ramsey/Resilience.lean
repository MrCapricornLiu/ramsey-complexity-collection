module
public import Ramsey.Edits
public import Ramsey.EditNumbers
public import Ramsey.EditParams

@[expose] public section

/-! # Edge edits, relabeling and arbitrary choice of field

Edge edits can create a homogeneous set, so the theorem deliberately
makes no assertion that all edited instances are unsatisfiable.
-/

noncomputable section
open scoped BigOperators Classical
open Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024

variable {m b : ℕ}

open Ramsey.Parity (editLimit editB editT editZ edit_capacity edit_union edit_params edit_exp)

/-- The two lower bounds after simultaneous editing and relabeling. -/
def Resilient (b : ℕ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∀ H : SimpleGraph (Vertex m), Edit (editLimit m b) G H →
    ∀ u : Equiv.Perm (Vertex m), ∀ g : RG m, simple g = reindex u H →
      (∀ (F : Type) [Field F], ∀ D < threshold b, ¬PC (ramseyInputs (Positions m) F g) D 1) ∧
      (∀ n, Parity.Refutation (Parity.leaf (Positions m) g) n →
        Real.exp ((editT b : ℝ)^2 / (16 * (3*(m:ℝ)^2+1))) ≤ 2*(n:ℝ))

def WideResilient (b : ℕ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∀ H : SimpleGraph (Vertex m), Edit (editLimit m b) G H →
    ∀ u : Equiv.Perm (Vertex m), WideAll b (reindex u H)

/-- Simultaneous passing tests, even after all edits and permutations. -/
def RobustTests (b : ℕ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∃ e : Fin (m-b) ⊕ Fin b ≃ Fin m, ∀ H : SimpleGraph (Vertex m), Edit (editLimit m b) G H →
    ∀ u : Equiv.Perm (Vertex m), HasTests e (reindex u H)

/-- At most 2^(-m) of the graphs admit any such failure. -/
theorem resilience_tests (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 8192*m ≤ b^2) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬((Resilient b G ∧ WideResilient b G) ∧
      RobustTests b G))) ≤ (1/2:ℝ)^m := by
  let T := Equiv.Perm (Vertex m) × (Fin (editLimit m b) → Vertex m × Vertex m)
  let U : T → Equiv.Perm (SimpleGraph (Vertex m)) :=
    fun p => (editPerm p.2).trans (reindex p.1)
  have hcount : Fintype.card T =
      (2^m : ℕ).factorial * ((2^m)*(2^m))^(editLimit m b) := by
    simp [T, Fintype.card_perm, Vertex]
  have hk' : 3*m ≤ b^2 := by omega
  obtain ⟨hw,hd,hz,hz',ht⟩ := edit_params hb hm hk
  let e : Fin (m-b) ⊕ Fin b ≃ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega)
  have h := family_tests U e hb hk' (edit_capacity hb hm hk')
  apply le_trans _ (h.trans (le_trans _ (edit_union hb hm hk')))
  · refine Finset.expect_le_expect fun G _ => flag_mono ?_
    intro hn
    by_contra hc
    apply hn
    have htst : ∀ H : SimpleGraph (Vertex m), Edit (editLimit m b) G H →
        ∀ u : Equiv.Perm (Vertex m), HasTests e (reindex u H) := by
      intro H hGH u
      obtain ⟨p,rfl⟩ := edit_cover hGH
      exact by_contra fun h' => hc ⟨(u,p),h'⟩
    refine ⟨⟨?_,fun H hGH u => (htst H hGH u).wide hb hk'⟩,e,htst⟩
    intro H hGH u g hg
    rw [← edit_exp]
    exact (htst H hGH u).bounds hb hw hd hz hz' ht g hg
  · rw [hcount]
    gcongr
    exact exp_half _

theorem resilience_wide (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 8192*m ≤ b^2) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬(Resilient b G ∧ WideResilient b G))) ≤ (1/2:ℝ)^m := by
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_) (resilience_tests hb hm hk)
  exact fun h hg => h hg.1

theorem resilience (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 8192*m ≤ b^2) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬Resilient b G)) ≤ (1/2:ℝ)^m := by
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_) (resilience_wide hb hm hk)
  exact fun h hg => h hg.1

end BinaryRamsey
