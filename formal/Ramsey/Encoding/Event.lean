module
public import Ramsey.Encoding.Pack
public import Ramsey.Encoding.Scale

@[expose] public section

/-! # One event handles all position-specific encodings and all edited graphs -/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey
namespace Ramsey.Encoding

variable {m b : ℕ} {ε : ℝ}

theorem typical (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 3*m ≤ b^2) :
    (𝔼 G : SimpleGraph (Vert m),
      flag (¬∃ e : Fin (m-b) ⊕ Fin b ≃ Fin m, AllTests e G)) ≤ (1/2:ℝ)^m := by
  let e : Fin (m-b) ⊕ Fin b ≃ Fin m :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_)
    (all_fail e hb hm hk fun L => compatible_packing e L (capacity hb hm hk))
  exact fun hn h => hn ⟨e,h⟩

def Robust (ε : ℝ) (G : SimpleGraph (Vert m)) : Prop :=
  let δ := ε^2/256
  let b := ⌊ε*(m:ℝ)/8⌋₊
  ∀ H : SimpleGraph (Vert m), Edit ⌊((2:ℝ)^m)^(2-ε)⌋₊ G H →
    ∀ (L : Names m) (g : RG m), simple g = H →
      (∀ (F : Type) [Field F] (D : ℕ), PC (inputs F g L) D 1 →
        δ/512 * (m:ℝ)^2 ≤ D) ∧
      (∀ n, Parity.Refutation (leaf g L) n →
        Real.exp ((δ/4096)^2/64 * (m:ℝ)^2) ≤ 2*(n:ℝ)) ∧
      (∀ a, 1 ≤ a → a ≤ m → ∀ n, ∀ π : Parity.ProductProof (leaf g L) a n,
        Real.exp ((δ/2^76)^a * δ / (2^72*(a:ℝ)) * (m:ℝ)^2) ≤ 4*(π.used.card:ℝ)) ∧
      (∀ (F : Type) [Field F] [Fintype F] (d n : ℕ),
        let q := Fintype.card F
        let w := (q-1)*d
        1 ≤ d → w ≤ b → 8*Blocks.constant q ≤ b →
          ResPC (inputs F g L) d n →
            Real.exp (fieldCoefficient δ q w * (m:ℝ)^2) ≤ 4*(n:ℝ))

end Ramsey.Encoding
