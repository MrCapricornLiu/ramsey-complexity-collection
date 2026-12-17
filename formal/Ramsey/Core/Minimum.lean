module
public import Ramsey.Core.Fill
public import Ramsey.ProductCover
public import Ramsey.EquationCover
public import Ramsey.LargeWidth

@[expose] public section

/-! # A graph-independent lower bound on the number of input clauses

Select any family of single-input consequences whose falsity sets cover
the cube. It costs more than m N²/1024 members. This applies with no
restriction on the field or degree in semantic resolution, and with no
restriction on factor degree in the product measure over the binary field.
-/

noncomputable section
open scoped Classical
open BinaryRamsey
namespace Ramsey

variable {m n d : ℕ} {g : RG m}

open Parity (K Func SupportedBy leaf)

/-- The two presentations of the allowed initial supports are identical. -/
theorem supported_ramsey (g : RG m) :
    SupportedBy (booleanEval '' ramseyInputs (Positions m) K g) =
      leaf (Positions m) g := by
  funext U
  apply propext
  constructor
  · rintro ⟨_,⟨_,⟨i,j,hij,x,y,rfl⟩,rfl⟩,h⟩
    exact ⟨i,j,hij,x,y,fun a ha => (show ∀ v : K, v ≠ 0 → v = 1 by decide) _ (h a ha)⟩
  · rintro ⟨i,j,hij,x,y,h⟩
    exact ⟨_,⟨_,⟨_,_,hij,x,y,rfl⟩,rfl⟩,fun a ha => (h a ha).trans_ne one_ne_zero⟩

namespace Core

theorem minimum {R : Type} [Fintype R] (hm : 4 ≤ m)
    (L : R → Set (Assignment m)) (hs : ∀ r, leaf (Positions m) g (L r))
    (hc : ∀ a, ∃ r, a ∈ L r) :
    m * (2^m)^2 < 1024 * Fintype.card R := by
  unfold leaf at hs
  choose i j hn u v h using hs
  let D : Requests (Position m) (Vertex m) R := ⟨i,j,u,v,hn⟩
  have hv : Fintype.card (Vertex m) = 2^m := by simp [Vertex]
  by_contra! hb
  obtain ⟨c,f,hf⟩ := D.fill g m hm hv (by rwa [hv])
  let a : Assignment m := fun z => z.elim c (fun t => f t.1 t.2)
  obtain ⟨r,hr⟩ := hc a
  have he := h r a hr
  rw [booleanEval_ramseyInput] at he
  split at he
  next he' =>
    obtain ⟨hu,hv',hw⟩ := he'
    obtain ⟨h₁,h₂⟩ := hf r hu hv'
    exact hw.elim h₁ (fun h => h h₂)
  next => exact zero_ne_one he

/-- Direct statement for a set of input clauses from the original model. -/
theorem small_satisfiable (g : RG m) (hm : 4 ≤ m) (U : Finset (Clause m))
    (hU : ∀ C ∈ U, IsInput (simple g) C) (hn : 1024 * U.card ≤ m * (2^m)^2) :
    ∃ a, ∀ C ∈ U, Sat a C := by
  let L := fun C : U => {a | ¬ Sat a C.val}
  have hs (C) : leaf (Positions m) g (L C) := by
    obtain ⟨i,j,hij,x,y,h⟩ := hU C.val C.property
    refine ⟨i,j,hij.ne,x,y,fun a ha => ?_⟩
    change ¬ Sat a C.val at ha
    rw [h] at ha
    rw [booleanEval_ramseyInput,ite_eq_left ((sat_clause g a i j x y).mp ha)]
  by_contra! h
  apply (minimum hm L hs ?_).not_ge (by simpa using hn)
  intro a
  obtain ⟨C,hC,h'⟩ := h a
  exact ⟨⟨C,hC⟩,h'⟩

theorem resolution {F : Type} [Field F] (hm : 4 ≤ m)
    (π : ResPC (ramseyInputs (Positions m) F g) d n) :
    m * (2^m)^2 < 512 * (n+1) := by
  obtain ⟨U,hu,hc,hl⟩ := π.small_cover
  let L := fun p : U => {a | booleanEval p.val a = 1}
  have hs (p) : leaf (Positions m) g (L p) := by
    obtain ⟨i,j,hij,x,y,h⟩ := hu p.property
    refine ⟨i,j,hij,x,y,fun a ha => ?_⟩
    change booleanEval p.val a = 1 at ha
    rw [h,booleanEval_ramseyInput] at ha
    rw [booleanEval_ramseyInput]
    split at ha
    · rename_i he
      exact ite_eq_left he
    · exact (zero_ne_one ha).elim
  have hc' (x) : ∃ r, x ∈ L r := by
    obtain ⟨p,hp,h⟩ := hc x
    exact ⟨⟨p,hp⟩,h⟩
  have h := minimum hm L hs hc'
  rw [Fintype.card_coe] at h
  omega

theorem products (hm : 4 ≤ m) (π : Parity.ProductProof (leaf (Positions m) g) d n) :
    m * (2^m)^2 < 1024 * π.used.card := by
  obtain ⟨T,ht,hs,hc⟩ := π.small_basis
  let L := fun f : T => {a | f.val a ≠ 0}
  have h (a) : ∃ f, a ∈ L f := by
    obtain ⟨f,hf,h⟩ := hc a
    exact ⟨⟨f,hf⟩,h⟩
  have hb := minimum (g:=g) hm L (fun f => hs f.val f.property) h
  rw [Fintype.card_coe] at hb
  omega

end Core
end Ramsey
