module
public import Ramsey.CellCover.Rates

/-! # Simultaneous avoidance and the rectangle hitting criterion -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellCover
open CellDag

variable {J Ω : Type} [Fintype J] [Nonempty J] [Fintype Ω]

/-- Strict finite union bound, with normalization cleared by multiplication. -/
theorem avoid (bad : J → Finset Ω)
    (h : ∀ j, Fintype.card J * (bad j).card < Fintype.card Ω) :
    ∃ x : Ω, ∀ j, x ∉ bad j := by
  have hs : ∑ j, Fintype.card J * (bad j).card < ∑ _ : J, Fintype.card Ω :=
    sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at hs
  have hu : (univ.biUnion bad).card < (univ : Finset Ω).card := by
    rw [card_univ]
    exact card_biUnion_le.trans_lt (Nat.lt_of_mul_lt_mul_left hs)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hu
  exact ⟨x,fun j hj => hx (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)⟩

variable [Nonempty Ω]

/-- A table with n trials misses a fixed event precisely when every entry
lies in its complement. Ineligible events impose no condition. -/
theorem hit_all (n : ℕ) (admissible : J → Prop) (event : J → Finset Ω)
    (h : ∀ j, admissible j →
      Fintype.card J * (Fintype.card Ω - (event j).card)^n < (Fintype.card Ω)^n) :
    ∃ A : Fin n → Ω, ∀ j, admissible j → ∃ i, A i ∈ event j := by
  let bad (j : J) : Finset (Fin n → Ω) :=
    if admissible j then Fintype.piFinset (fun _ : Fin n => (event j)ᶜ) else ∅
  have hc (j : J) : Fintype.card J * (bad j).card < Fintype.card (Fin n → Ω) := by
    by_cases hj : admissible j
    · simpa only [bad,hj,↓reduceIte,Fintype.card_piFinset,card_compl,
        prod_const,card_univ,Fintype.card_fin,Fintype.card_fun] using h j hj
    simp only [bad,hj,↓reduceIte,card_empty,mul_zero]
    exact Fintype.card_pos
  obtain ⟨A,hA⟩ := avoid bad hc
  refine ⟨A,?_⟩
  intro j hj
  by_contra hmiss
  apply hA j
  simp only [bad,hj,↓reduceIte,Fintype.mem_piFinset,mem_compl]
  exact fun i hi => hmiss ⟨i,hi⟩

end Ramsey.CellCover
