module
public import Ramsey.ExpansionEnd.Restriction

/-! # Realizing a sixteen-port board by one small-support involution -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.ExpansionEnd
open Palette Palette.Maximum Expansion BinaryRamsey

variable {m a L R : ℕ}

/-- Four output bits specify one of sixteen ports. -/
def port (a : ℕ) (u : Vert a) : Fin 16 := (Palette.bits 4).symm (packed a 4 u)

theorem port_rich (ha : 8 ≤ a) (F : Type) [Field F] :
    Rich (port a) (rm F (a/32)) := by
  intro i f hf h
  apply rich_packed_half a 4 ha F (Palette.bits 4 i) f hf
  intro u hu
  apply h u
  unfold port
  rw [hu,Equiv.symm_apply_apply]

/-- One suffix holds a pigeon address followed by a word with a rich
port map. Each suffix needs at most one transposition. -/
theorem realize (board : BoardGoal)
    (E : Positions m → Fin 16 → Vert (partBits m)) (he : ExpansionGraph.Expand E R)
    (hr : 40 ≤ R) (ha : 8 ≤ a) (hc : 3*m ≤ 48*2^partBits m)
    (hm : partBits m + (partBits m+6+a) ≤ m)
    (hl : 2^(partBits m+6+a+1) ≤ L) :
    ∃ p : Names m, Involutive p ∧ p.support.card ≤ L ∧
      ∀ g : RG m, simple g = instanceGraph p →
      ∀ (F : Type) [Field F] (D : ℕ), PC (cliqueInputs (Positions m) F g) D 1 →
        (R/512) * (a/32+1) ≤ D := by
  let d := partBits m
  let w := d+6+a
  let b := m-w
  have hp : d ≤ b := by unfold b w d; omega
  have hsplit : b + w = m := by unfold b w d; omega
  have htag : Fintype.card (Positions m) ≤ Fintype.card (Vert (d+6)) := by
    simp only [Positions,Vert,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_add]
    unfold d
    omega
  obtain ⟨tag⟩ := Embedding.nonempty_of_card_le htag
  let γ (i : Positions m) (u : Vert a) := E i (port a u)
  let inner := columns (show d+6+a = w by rfl)
  let τ := decode inner tag γ
  let p := exchange (columns hsplit) τ
  refine ⟨p,trade_twice _ _,(Palette.support_le _ _).trans hl,?_⟩
  intro g hg F _ D h
  have hs : Section (columns hsplit) τ g :=
    section_of_exchange (show d ≤ m by omega) hp hsplit hg
  have hpc : PC (boardInputs E (port a) F) D 1 :=
    address_section inner tag γ (zero_section hs h)
  exact board (Positions m) (Vert d) E R hr he a (port a) F (port_rich ha F) D hpc

end Ramsey.ExpansionEnd
