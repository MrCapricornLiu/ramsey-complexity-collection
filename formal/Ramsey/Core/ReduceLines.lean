module
public import Ramsey.Core.Reduce

@[expose] public section

/-! # The same construction also minimizes the number of lines

Turn each Boolean product proof line into a single polynomial equation.
Its degree is unrestricted here. The resulting proof has exactly the
same nodes, so the usual input-cover bound applies.
-/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey

open Parity (K V_rep ProductProof SupportedBy)

variable {σ I : Type} {w n u : ℕ}

/-- Represent every line by one polynomial over the binary field.
This preserves line count without asserting a bound on the new degree. -/
theorem Parity.ProductProof.equations {A : Set (MvPolynomial σ K)}
    (π : ProductProof (SupportedBy (booleanEval '' A)) w n) :
    ∃ d, Nonempty (ResPC A d n) := by
  have ht (i) (j) : ∃ p : MvPolynomial σ K, booleanEval p = π.term i j := by
    obtain ⟨ι,S,f,hf,he⟩ := π.product i j
    choose P _ hP using fun z : S => V_rep (hf z.val z.property)
    refine ⟨∏ z, P z,?_⟩
    rw [he,← prod_attach S]
    funext x
    rw [booleanEval,map_prod,prod_apply]
    exact prod_congr rfl fun z _ => congrFun (hP z) x
  choose Q hQ using ht
  let P (i) := ∑ j, Q i j
  have hl (i) (x) : falsifies {P i} x ↔ π.line i x ≠ 0 := by
    have he : booleanEval (P i) x = π.line i x := by
      unfold P
      rw [booleanEval,map_sum,π.shape,Finset.sum_apply]
      exact sum_congr rfl fun j _ => congrFun (hQ i j) x
    simp [falsifies,he]
  refine ⟨univ.sup (fun i => (P i).totalDegree),⟨⟨fun i => {P i},?_,?_,?_⟩⟩⟩
  · intro i q hq
    rw [mem_singleton.mp hq]
    exact le_sup (f:=fun j => (P j).totalDegree) (mem_univ i)
  · intro i
    rcases π.rule i with ⟨_,⟨p,hp,rfl⟩,h⟩ | ⟨j,k,hj,hk,h⟩
    · exact .inl ⟨p,hp,fun x hx => (show ∀ b : K, b ≠ 0 → b = 1 by decide) _
        (h x ((hl i x).mp hx))⟩
    · exact .inr ⟨j,k,hj,hk,fun x hx =>
        (h x ((hl i x).mp hx)).imp (hl j x).mpr (hl k x).mpr⟩
  · obtain ⟨i,hi⟩ := π.root
    exact ⟨i, fun x => (hl i x).mpr (by simp [hi])⟩

namespace Core

open StrictResPC (indicator indicator_one)

/-- The 2u−1 lines of the selector construction are optimal, even when
competing proofs may use arbitrarily many products of any factor degree. -/
theorem products_lines_lower {B : I → Finset (σ × Bool)} (hm : IsLeast (coreSizes B) u)
    (π : ProductProof (SupportedBy (inputs B)) w n) : 2*u-1 ≤ n := by
  have he : inputs B = booleanEval '' Set.range (indicator K ∘ B) := by
    rw [← Set.range_comp]
    rfl
  rw [he] at π
  obtain ⟨_,⟨P⟩⟩ := π.equations
  obtain ⟨T,ht,hc,hs⟩ := P.small_cover
  have hi (p : T) : ∃ i, indicator K (B i) = p.val := ht p.property
  choose i hi using hi
  have hv : (T.attach.image i).card ∈ coreSizes B := by
    refine ⟨T.attach.image i,rfl,?_⟩
    push Not
    intro x
    obtain ⟨p,hp,hx⟩ := hc x
    let t : T := ⟨p,hp⟩
    refine ⟨i t,mem_image_of_mem _ (mem_attach _ _),(indicator_one K _ _).mp ?_⟩
    rw [hi]
    exact hx
  have h : u ≤ T.card := (hm.2 hv).trans (card_image_le.trans card_attach.le)
  omega

end Core
end Ramsey
