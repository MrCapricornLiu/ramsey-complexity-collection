module
public import Ramsey.Mass.Cover
public import Ramsey.Mass.Typical
public import Ramsey.Core.Actual

@[expose] public section

/-! # Tight input complexity on a typical graph

After the graph and its labeling are known, short trees exist. Even
at arbitrary degree and with sharing, one needs a constant fraction
of the input count. Every smaller subfamily has a solution for *each*
prescribed value of the selector.
-/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Finset
namespace Ramsey.Mass

variable {m : ℕ}

def Tight (m : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  Local.Sharp m G ∧
  (∀ U : Finset (Clause m), (∀ C ∈ U, IsInput G C) →
    2^32 * U.card ≤ m^2*(2^m)^2 →
    ∀ c : Bool, ∃ a : Assignment m, a none = c ∧ ∀ C ∈ U, Sat a C) ∧
  ∀ g : RG m, simple g = G → ∀ d n,
    (∀ (F : Type) [Field F], ResPC (ramseyInputs (Positions m) F g) d n →
       m^2*(2^m)^2 < 2^31*(n+1)) ∧
    (∀ π : Parity.ProductProof (Parity.leaf (Positions m) g) d n,
       m^2*(2^m)^2 < 2^32*π.used.card)

theorem tight_typical (hm : 65536 ≤ m) :
    (𝔼 G : SimpleGraph (Vert m),
      flag (¬∀ u : Equiv.Perm (Vert m), Tight m (reindex u G))) ≤ 4*(1/2:ℝ)^m := by
  have h := joint hm
  rw [← expect_simple] at h ⊢
  refine le_trans (expect_le_expect fun g _ => flag_mono ?_) h
  intro hf hh
  apply hf
  intro u
  obtain ⟨he,hL⟩ := hh u
  refine ⟨hL,?_,?_⟩
  · intro U hU hn c
    exact (he (fun x y => g (u x) (u y)) rfl c).small_satisfiable U hU hn
  intro a ha d n
  exact ⟨fun _ _ π => (he a ha false).resolution π,(he a ha false).products⟩

end Ramsey.Mass
