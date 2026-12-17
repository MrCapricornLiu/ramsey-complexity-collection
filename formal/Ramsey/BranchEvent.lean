module
public import Ramsey.BranchPC
public import Ramsey.BranchSemantic
public import Ramsey.Simultaneous
public import Ramsey.WideNumbers

@[expose] public section

/-! # The two ordinary clique formulas on the same random graph -/

noncomputable section
open scoped BigOperators Classical
open Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024
variable {m : ℕ}
open Ramsey.Parity (rb batches rz rt robust_params robust_size full_capacity full_union)

/-- The clique formula on the given graph has no solution. The diagonal
is forbidden by the fact that a simple graph has no loops. -/
def NoClique (G : SimpleGraph (Vertex m)) : Prop :=
  ¬∃ x : Positions m → Vertex m, ∀ i j, i ≠ j → G.Adj (x i) (x j)

/-- This statement has no selector. All degrees use the original block
variables, and the support of a leaf forbids one pair from the graph. -/
def BranchBounds (G : SimpleGraph (Vertex m)) : Prop :=
  NoClique G ∧ FieldBounds G ∧ ∀ g : RG m, simple g = G →
    (∀ (F : Type) [Field F], ∀ D < threshold (m/8), ¬PC (cliqueInputs (Positions m) F g) D 1) ∧
    (∀ n, Parity.Refutation (Parity.cliqueLeaf g) n → Real.exp ((m:ℝ)^2 / 2^45) ≤ n) ∧
    (2^73 ≤ m → ∀ w s n, 1 ≤ w → Parity.DepthFour (Parity.cliqueLeaf g) w s n →
      (w ≤ m → Real.exp ((m:ℝ)^2 / ((w:ℝ) * 2^(72+77*w))) ≤ 4*(s:ℝ)) ∧
      (2^(156*w) ≤ m → Real.exp ((m:ℝ)*Real.sqrt m / 2^72) ≤ 4*(s:ℝ)))

theorem branch_of_test (hm : 2^23 ≤ m)
    {e : Fin (m - rb m) ⊕ Fin (rb m) ≃ Fin m} {G : SimpleGraph (Vertex m)}
    (hn : NoClique G) (hj : HasTests e G) : BranchBounds G := by
  obtain ⟨hb,hk,_,hw,hd,ht⟩ := robust_params hm
  refine ⟨hn,hj.fields hb hk,fun g hg => ?_⟩
  have H := hj g hg
  refine ⟨fun F _ => H.clique_pc hb F,fun n π => robust_size hm (H.clique_affine hb hw hd
    (by unfold rz; positivity) (by unfold rz; norm_num) ht n π),?_⟩
  intro hm' w s n hw π
  have hl : Parity.WideProfile m (m/8) (Parity.cliqueLeaf g) := H.clique_wide hb hk
  exact ⟨fun hm'' => hl.explicit hm' hw hm'' π,fun hm'' => hl.growing hm' hw hm'' π⟩

theorem no_both (g : RG m) (u : Equiv.Perm (Vertex m))
    (hn : ¬RamseyBad (Positions m) g) :
    NoClique (reindex u (simple g)) ∧ NoClique (reindex u (simple g)ᶜ) := by
  constructor
  · rintro ⟨x,hx⟩
    apply hn
    refine ⟨fun i => u (x i),true,?_,fun i j hij => (simple_adj _ _ _).mp (hx i j hij)⟩
    intro i j h
    exact of_not_not fun hij => (hx i j hij).ne (u.injective h)
  · rintro ⟨x,hx⟩
    apply hn
    refine ⟨fun i => u (x i),false,?_,?_⟩
    · intro i j h
      exact of_not_not fun hij => (hx i j hij).ne (u.injective h)
    intro i j hij
    exact Bool.eq_false_iff.mpr fun he =>
      ((SimpleGraph.compl_adj _ _ _).mp (hx i j hij)).2 ((simple_adj _ _ _).mpr he)

/-- Union over labelings, and then over the graph and its complement.
The bad homogeneous tuple only needs to be counted once. -/
theorem both_cliques (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬∀ u : Equiv.Perm (Vertex m),
      BranchBounds (reindex u G) ∧ BranchBounds (reindex u Gᶜ))) ≤ 3*(1/2:ℝ)^m := by
  obtain ⟨hb,hk,_,_⟩ := robust_params hm
  let e : Fin (m-rb m) ⊕ Fin (rb m) ≃ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,rb]
    omega)
  let fail := fun G : SimpleGraph (Vertex m) =>
    ∃ u : Equiv.Perm (Vertex m), ¬HasTests e (reindex u G)
  have h₂ : (𝔼 G, flag (fail G)) ≤ (1/2:ℝ)^m := by
    refine (family_tests reindex e hb hk (full_capacity hm)).trans ?_
    simp only [Fintype.card_perm, Vert, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    apply le_trans _ (full_union hm)
    change _ ≤ _ * ((1 + (exCount m (rb m) : ℝ)) * _)
    gcongr
    exact exp_half _
  let p := Function.Involutive.toPerm (fun G : SimpleGraph (Vertex m) => Gᶜ) compl_compl
  have h₃ : (𝔼 G, flag (fail Gᶜ)) ≤ (1/2:ℝ)^m :=
    le_trans (Fintype.expect_equiv p _ (fun G => flag (fail G)) (fun _ => rfl)).le h₂
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  rw [← expect_simple] at h₂ h₃ ⊢
  rw [show 3*(1/2:ℝ)^m = (1/2:ℝ)^m + (1/2:ℝ)^m + (1/2:ℝ)^m by ring]
  apply le_trans _ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  have good (hn : ¬RamseyBad (Fin (3*m)) g) (h : ¬fail (simple g)) (hc : ¬fail (simple g)ᶜ) :
      ∀ u, BranchBounds (reindex u (simple g)) ∧ BranchBounds (reindex u (simple g)ᶜ) := by
    intro u
    have hx := no_both g u hn
    exact ⟨branch_of_test (e:=e) hm hx.1 (by_contra fun hx => h ⟨u,hx⟩),
      branch_of_test (e:=e) hm hx.2 (by_contra fun hx => hc ⟨u,hx⟩)⟩
  simp only [flag]
  split_ifs <;> norm_num1
  exact False.elim (by solve_by_elim)

end BinaryRamsey
