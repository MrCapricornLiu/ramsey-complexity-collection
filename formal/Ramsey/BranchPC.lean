module
public import Ramsey.WitnessMap

@[expose] public section

/-! # Polynomial calculus for the binary clique formula on the original graph -/

noncomputable section
open MvPolynomial
namespace Ramsey

/-- Each pair of distinct positions must name adjacent vertices.
Since `edge g x x = false`, these inputs also forbid collisions. -/
def cliqueInputs (ι F : Type) [Field F] {m : ℕ} (g : RG m) :
    Set (MvPolynomial (ι × Fin m) F) :=
  {q | ∃ i j, i ≠ j ∧ ∃ x y : Vert m, edge g x y = false ∧ q = forbid i j x y}

theorem pin_clique_input {a b m : ℕ} {F : Type} [Field F]
    (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a)
    (hp : Function.Injective p) (g : RG m) :
    ∀ q ∈ cliqueInputs (Positions m) F g, bind₁ (fun v => pin e p (some v)) q = 0 ∨
      bind₁ (fun v => pin e p (some v)) q ∈
        inputs (sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) g)) F := by
  rintro _ ⟨i, j, hij, x, y, hxy, rfl⟩
  have htest (k : Positions m) (z : Vert m) :
      bind₁ (fun v => pin e p (some v)) (blockIndicator (F := F) k z) =
        bind₁ (pin e p) (labelTest k z) := by
    rw [blockIndicator, labelTest, map_prod, map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    cases z u <;> simp
  have hsel : bind₁ (pin (F := F) e p) (selector g x y) = 1 := by
    by_cases h : x = y <;> simp [selector, h, hxy, pin]
  have hpair := pin_input (F := F) e p hp g (ramseyInput g i j x y) ⟨i, j, hij, x, y, rfl⟩
  rw [ramseyInput, map_mul, hsel, mul_one, map_mul] at hpair
  rw [forbid, map_mul, htest, htest]
  exact hpair

/-- A passing prefix test for the chosen field rules out low-degree
refutations of the clique formula without a selector variable. -/
theorem Witnesses.clique_pc {a b m : ℕ} {e : Fin a ⊕ Fin b ≃ Fin m} {g : RG m}
    (h : Witnesses e g) (hb : 512 ≤ b) (F : Type) [Field F] (D : ℕ)
    (hd : D < threshold b) : ¬PC (cliqueInputs (Positions m) F g) D 1 := by
  intro hpc
  obtain ⟨p, hp, ht⟩ := h F
  apply no_pc_of_regular (by omega : 3 ≤ b / 8) hd ht
  exact pc_substitution (fun v => pin e p (some v)) (fun v => pin_leaf e p (some v))
    (pin_clique_input e p hp g) hpc

end Ramsey
