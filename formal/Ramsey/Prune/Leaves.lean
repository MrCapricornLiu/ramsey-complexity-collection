module
public import Ramsey.Prune.Family

/-! # Encoding a restricted leaf by one fixed bad edge and a product mask -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open BinaryRamsey CellTree
open Parity (K Func V)
open Signed (rowSign spin Side xkey valPair)

variable {m n d t l : ℕ}
    {G : SimpleGraph (Vert m)} {w : Names m} {P : Local.Query (Variable m)}
    {A : Set (Local.Query (Variable m))} {ω : Signed.Bits (3*m) n}
    {a : Label m n} {μ : Side (3*m) n → ℝ}

def Model (G : SimpleGraph (Vert m)) (ω : Signed.Bits (3*m) n) (a : Label m n) :=
  ∀ i j : Position m, i < j → ∀ x y, G.Adj (a i x) (a j y) ↔ ω (xkey (i,j) (x,y)) = true

def relabel (w : Names m) (a : Label m n) : Label m n :=
  fun i x => (w i).symm (a i x)

def mask (i j : Position m) (u v : Vert m) (a : Label m n) : Mask m n :=
  fun k z => decide ((k=i → a k z = u) ∧ (k=j → a k z = v))

theorem allowed (h : Model G ω a) (hs : Sound G w P) :
    ∃ b : Mask m n,
      ({X | booleanEval P (encode (relabel w a) X) = 1} : Set (Side (3*m) n)) ⊆ {X | accept b X}
      ∧ ∀ f : Side (3*m) n → ℝ, (∀ X, f X ≠ 0 → accept b X) → Killed ω f := by
  obtain ⟨i,j,hij,u,v,hn,hp⟩ := hs
  let a' := relabel w a
  refine ⟨mask i j u v a',?_,?_⟩
  · intro X hX k
    obtain ⟨hu,hv⟩ := hp (encode a' X) rfl hX
    apply decide_eq_true
    constructor
    · rintro rfl; exact hu
    rintro rfl; exact hv
  intro f hf
  refine ⟨(i,j),(Signed.mem_edges _).mpr hij,fun X hx => ?_⟩
  have hb := hf X hx
  have hi : a' i (X i) = u := (of_decide_eq_true (hb i)).1 rfl
  have hj : a' j (X j) = v := (of_decide_eq_true (hb j)).2 rfl
  have hi' : a i (X i) = w i u := by rw [← hi]; exact ((w i).apply_symm_apply _).symm
  have hj' : a j (X j) = w j v := by rw [← hj]; exact ((w j).apply_symm_apply _).symm
  have he := h i j hij (X i) (X j)
  rw [hi',hj'] at he
  have hh := Bool.eq_false_iff.mpr (mt he.mpr hn)
  simp [rowSign,spin,valPair,hh]

def Good (ω : Signed.Bits (3*m) n) (d t : ℕ) : Prop :=
  ∀ f ∈ family m n d, Low ω t f

theorem leaves (hw : Witness ω t μ) (h : Model G ω a) (hg : Good ω d t)
    (ha : ∀ P ∈ A, Sound G w P) : ∀ P ∈ A,
    ∃ T : Set (Side (3*m) n),
      {X | booleanEval P (encode (relabel w a) X) = 1} ⊆ T ∧
      Small d μ (encode (relabel w a)) T ((1/2:ℝ)^(8*t^2)) := by
  intro P hP
  obtain ⟨b,hb,hb'⟩ := allowed h (ha P hP)
  refine ⟨_,hb,fun f hf => ?_⟩
  let s : Seed m n d := (⟨f,hf⟩,relabel w a,b)
  have hs : test s ∈ family m n d := mem_image_of_mem _ (mem_univ s)
  apply hw.2 (test s) (hg _ hs)
  apply hb'
  intro X hx
  by_contra hX
  apply hx
  simp [test,s,Guards.mark,hX]

end Ramsey.Prune
