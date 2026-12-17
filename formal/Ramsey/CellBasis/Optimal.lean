module
public import Ramsey.CellBasis.Evaluations

/-! # Every interpolating partition uses at least this many nonempty parts -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree

variable {n d : ℕ} {C : Type}

def Separates (d : ℕ) (c : Cube n → C) : Prop :=
  ∀ x, ∃ f ∈ V (Fin n) d, ∀ y, c y = c x → f y = if y = x then 1 else 0

theorem separates_of_independent {c : Cube n → Colour n d}
    (hi : LinearIndependent K (fun x => candidate n d (x,c x))) : Separates d c := by
  intro x
  obtain ⟨z,hz⟩ := interpolate hi x
  refine ⟨(z (c x)).val,(z (c x)).property,?_⟩
  intro y hy
  have he := hz y
  rw [candidate_apply,hy] at he
  exact he

theorem degree_dimension (n d : ℕ) : finrank K (V (Fin n) d) ≤ volume n d := by
  let A := univ.filter fun S : Finset (Fin n) => S.card ≤ d
  have hc : A.card = volume n d := by
    have each (j : ℕ) :
        (univ.filter fun S : Finset (Fin n) => S.card = j) =
          (univ : Finset (Fin n)).powersetCard j := by
      ext S
      simp [mem_powersetCard]
    have he := sum_card_fiberwise_eq_card_filter (univ : Finset (Finset (Fin n)))
      (range (d+1)) Finset.card
    simpa only [each,card_powersetCard,card_univ,Fintype.card_fin,mem_range,
      Nat.lt_succ_iff,volume,A] using he.symm
  let p : A → Func (Fin n) := fun S => bitMon K S.val
  have hw : V (Fin n) d ≤ Submodule.span K (Set.range p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨S,hS,rfl⟩
    exact Submodule.subset_span ⟨⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩⟩,rfl⟩
  exact (Submodule.finrank_mono hw).trans
    ((finrank_range_le_card p).trans_eq ((Fintype.card_coe A).trans hc))

def evalAt (d : ℕ) (x : Cube n) : Dual K (V (Fin n) d) where
  toFun p := p.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Separates.cell_bound {c : Cube n → C} (hc : Separates d c)
    (A : Finset (Cube n)) (ha : ∀ x ∈ A, ∀ y ∈ A, c x = c y) :
    A.card ≤ volume n d := by
  have hi : LinearIndependent K (fun x : A => evalAt d x.val) := by
    apply independent_of_tests _ (fun _ => 0)
    intro x
    obtain ⟨f,hf,h⟩ := hc x.val
    refine ⟨⟨f,hf⟩,?_,?_⟩
    · exact (h _ rfl).trans (ite_eq_left rfl)
    · intro y _ hn
      exact (h _ (ha _ y.property _ x.property)).trans
        (ite_eq_right fun e => hn (Subtype.ext e))
  have hd := hi.fintype_card_le_finrank
  rw [Fintype.card_coe,Subspace.dual_finrank_eq] at hd
  exact hd.trans (degree_dimension n d)

theorem Separates.pieces_le [DecidableEq C] {c : Cube n → C} (hc : Separates d c) :
    pieces n d ≤ (univ.image c).card := by
  apply (ceilDiv_le_iff_le_mul (volume_pos n d)).mpr
  have he := sum_card_fiberwise_eq_card_filter univ (univ.image c) c
  have full : (univ.filter fun x => c x ∈ univ.image c) = univ := by
    ext x
    simp
  rw [full,card_univ] at he
  calc
    2^n = Fintype.card (Cube n) := by simp [Cube,Point]
    _ = _ := he.symm
    _ ≤ ∑ _ ∈ univ.image c, volume n d := by
      refine sum_le_sum fun i _ => hc.cell_bound _ ?_
      exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem Separates.onto {c : Cube n → Colour n d} (hc : Separates d c) : Surjective c := by
  have hcard : Fintype.card (Colour n d) ≤ (univ.image c).card := by
    simpa [Colour] using hc.pieces_le
  have he := (card_eq_iff_eq_univ (univ.image c)).mp
    (Nat.le_antisymm (card_le_univ _) hcard)
  intro i
  obtain ⟨x,_,hx⟩ := mem_image.mp (show i ∈ univ.image c by rw [he]; exact mem_univ _)
  exact ⟨x,hx⟩

end Ramsey.CellBasis
