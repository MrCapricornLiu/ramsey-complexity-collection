module
public import Ramsey.Signed.Restriction

/-! # A uniform exact optimum and all induced patterns on the two sides -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Excess

open Signed Guards

def FreePattern {r n d : ℕ} (T : Tables r n d) (A B : Finset (Fin r))
    (E : Finset (Edge r)) (X Y : Side r n) : Prop :=
  LinearIndependent (ZMod 2) (fun e : ↥(focus A B E) => assigned T X Y e.val)

def AllPatterns {r n : ℕ} (ω : Bits r n) (ε : ℝ) : Prop :=
  ∀ d (T : Tables r n d), Tests (graph ω) d T →
  ∀ (A B : Finset (Fin r)) (E : Finset (Edge r)),
    0 < patternProb ω A B E ∧
    (𝔼 X, 𝔼 Y, mark (Pattern ω A B E X Y ∧ ¬ FreePattern T A B E X Y)) /
      patternProb ω A B E ≤ ε ∧
    ∃ X Y, Pattern ω A B E X Y ∧ FreePattern T A B E X Y

def PatternGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → 2^(4096*r) ≤ n →
    (𝔼 ω : Bits r n, mark (¬
      (IsLeast {d : ℕ | ∃ T : Tables r n d, Tests (graph ω) d T} (r*r) ∧
         AllPatterns ω ε))) < ε

end Ramsey.Excess
