module
public import Ramsey.CellBatch.Separation
public import Ramsey.CellBasis.Result

/-! # Three classes of pairs and their exact falsity sets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBatch
open CellDag BinaryRamsey Local Local.Search
open Parity (K V Func)

variable {m : ℕ}

def Interpolates (χ : Point m → Fin 3) : Prop :=
  ∀ z, ∃ f ∈ V (Pair m) (degree m - 2),
    ∀ w, χ w = χ z → f w = if w = z then 1 else 0

/-- The same colouring of pairs of vertex names works at all position pairs. -/
theorem three (hm : Volumes m) : ∃ χ : Point m → Fin 3, Interpolates χ := by
  have hp : CellTree.pieces (2*m) (degree m - 2) ≤ 3 := by
    apply (ceilDiv_le_iff_le_mul (CellBasis.volume_pos _ _)).mpr
    rw [Nat.mul_comm _ 3]
    exact hm.pairs
  let e : Fin (2*m) ≃ Pair m := Fintype.equivOfCardEq (by simp [Pair,two_mul])
  have hi : Injective (fun z : Point m => z ∘ e) := e.surjective.injective_comp_right
  obtain ⟨c,hc⟩ := CellBasis.split_all (2*m) (degree m - 2)
  refine ⟨fun z => Fin.castLE hp (c (z ∘ e)),?_⟩
  intro z
  obtain ⟨f,hf,he⟩ := hc (z ∘ e)
  refine ⟨_,pull e hf,fun w hw => ?_⟩
  rw [he _ (Fin.castLE_injective hp hw)]
  exact if_congr hi.eq_iff rfl rfl

def region (g : RG m) (i : Pairs m) (S : Finset (Point m)) : Set (Assignment m) :=
  {x | readPair i x ∈ S ∧ Bad g (x none) (readPair i x)}

variable {χ : Point m → Fin 3} {j : Fin 3} {S : Finset (Point m)}

/-- On the outside assignment's selector slice, separate its pair from all
requested violations. On the other slice, use the constant one. -/
theorem outside (hm : 32 ≤ m) (hχ : Interpolates χ)
    (hs : ∀ z ∈ S, χ z = j) (g : RG m) (i : Pairs m)
    (x : Assignment m) (hx : x ∉ region g i S) :
    ∃ P : MvPolynomial (Variable m) K, P.totalDegree ≤ degree m ∧
      booleanEval P x = 0 ∧ ∀ y ∈ region g i S, booleanEval P y = 1 := by
  let T := S.filter (Bad g (x none))
  have hx' : readPair i x ∉ T := fun h => hx (mem_filter.mp h)
  obtain ⟨f,hf,fx,fy⟩ := separate (d := degree m - 2) T (by
    intro z hz
    obtain ⟨f,hf,he⟩ := hχ z
    refine ⟨f,hf,fun w hw => ?_⟩
    have hc : χ w = χ z := by rw [hs z (mem_filter.mp hz).1,hs w (mem_filter.mp hw).1]
    rw [he _ hc]
    split_ifs <;> rfl) _ hx'
  have hd : 1 + (degree m - 2 + 1) ≤ degree m := by
    unfold degree roots
    have := Nat.sqrt_le_self m
    omega
  let G := 1 - literal (σ := Variable m) none (x none) * (1 - f ∘ readPair i)
  have hg : G ∈ V (Variable m) (degree m) := by
    refine Submodule.sub_mem _ (Parity.one_V _ _) (Parity.V_mono _ hd ?_)
    exact Parity.mul_V (literal_mem _ _) (Submodule.sub_mem _ (Parity.one_V _ _) (Near.lift i hf))
  obtain ⟨P,hP,hG⟩ := Parity.V_rep hg
  refine ⟨P,hP,?_,?_⟩
  · simp [hG,G,literal,fx]
  · intro y hy
    by_cases hc : y none = x none
    · have hy' : readPair i y ∈ T := mem_filter.mpr ⟨hy.1,hc ▸ hy.2⟩
      simp [hG,G,fy _ hy']
    simp [hG,G,literal,hc]

/-- One formal polynomial for each outside assignment suffices. -/
theorem exact_line (hm : 32 ≤ m) (hχ : Interpolates χ)
    (hs : ∀ z ∈ S, χ z = j) (g : RG m) (i : Pairs m) :
    ∃ D : Line (Variable m) K, Bound (degree m) D ∧
      ∀ x, falsifies D x ↔ x ∈ region g i S := by
  let I := {x : Assignment m // x ∉ region g i S}
  choose P hd hz ho using fun x : I => outside hm hχ hs g i x x.property
  refine ⟨univ.image P,?_,fun x => ⟨?_,?_⟩⟩
  · unfold Bound
    rw [forall_mem_image]
    exact fun i _ => hd i
  · intro h
    by_contra hx
    let y : I := ⟨x,hx⟩
    exact h _ (mem_image_of_mem _ (mem_univ y)) (hz y)
  · intro hx p hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hp
    rw [ho y x hx]
    exact one_ne_zero

end Ramsey.CellBatch
