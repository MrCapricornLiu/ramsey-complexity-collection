module
public import Ramsey.Strict
public import Ramsey.ProductCover
public import Ramsey.Local.Model

@[expose] public section

/-! # Three optima for one signed CNF

Clause indices retain multiplicities. The sets of input polynomials and
input functions can identify several indices, so a cover of the cube is
lifted back by choosing one index per member.
-/

noncomputable section
open scoped Classical
open MvPolynomial (totalDegree_finsetProd)
open Module (finrank)
namespace Ramsey.Core

open StrictResPC (clause indicator literal_degree indicator_one falsifies_clause)
open Parity (Func K SupportedBy V ProductProof)

variable {σ I : Type} {B : I → Finset (σ × Bool)} {a p W w u : ℕ}

/-- Cardinalities of unsatisfiable subfamilies of the original signed clauses. -/
def coreSizes (B : I → Finset (σ × Bool)) : Set ℕ :=
  {v | ∃ U : Finset I, U.card = v ∧ ¬ ∃ x : σ → Bool, ∀ i ∈ U, ∃ l ∈ B i, x l.1 = l.2}

private theorem lower_cover {α : Type} (f : I → α) (bad : α → (σ → Bool) → Prop)
    (he : ∀ i x, bad (f i) x ↔ ∀ l ∈ B i, x l.1 ≠ l.2)
    (hm : IsLeast (coreSizes B) u) {T : Finset α} (ht : (↑T : Set α) ⊆ Set.range f)
    (hc : ∀ x, ∃ z ∈ T, bad z x) : u ≤ T.card := by
  have h (z : T) : ∃ i, f i = z.val := ht z.property
  choose g hg using h
  have hv : (T.attach.image g).card ∈ coreSizes B := by
    refine ⟨T.attach.image g,rfl,?_⟩
    push Not
    intro x
    obtain ⟨z,hz,hx⟩ := hc x
    refine ⟨g ⟨z,hz⟩,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),(he _ _).mp ?_⟩
    rw [hg]
    exact hx
  exact (hm.2 hv).trans (Finset.card_image_le.trans (le_of_eq Finset.card_attach))

/-- Permitting a consequence of one input leaves the node optimum unchanged. -/
theorem equations_optimum [Finite I] (F : Type) [Field F] [Fact p.Prime]
    [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
    (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    (hB : ∀ i, (B i).card ≤ W)
    (hu : ¬ ∃ x : σ → Bool, ∀ i, ∃ l ∈ B i, x l.1 = l.2) :
    ∃ u, IsLeast (coreSizes B) u ∧
      IsLeast {s | Nonempty (StrictResPC (clause F ∘ B) a s)} (2*u-1) ∧
      IsLeast {s | Nonempty (ResPC (Set.range (indicator F ∘ B)) a s)} (2*u-1) := by
  obtain ⟨u,hm,hs⟩ := StrictResPC.cnf_optimum F ha hw hB hu
  refine ⟨u,hm,hs,?_,?_⟩
  · obtain ⟨π⟩ := hs.1
    exact ⟨π.toResPC (P:=indicator F ∘ B) fun i x =>
      (falsifies_clause F (B i) x).trans (indicator_one F _ _).symm⟩
  · rintro n ⟨π⟩
    obtain ⟨T,ht,hc,hsize⟩ := π.small_cover
    have := lower_cover (indicator F ∘ B) (fun P x => booleanEval P x = 1)
      (fun i x => indicator_one F (B i) x) hm ht hc
    omega

/-- Falsity functions of exactly the same input clauses, evaluated over the binary field. -/
def inputs (B : I → Finset (σ × Bool)) : Set (Func σ) :=
  Set.range (booleanEval ∘ indicator K ∘ B)

private theorem nonzero (L : Finset (σ × Bool)) (x : σ → Bool) :
    booleanEval (indicator K L) x ≠ 0 ↔ ∀ l ∈ L, x l.1 ≠ l.2 :=
  (show ∀ y : K, y ≠ 0 ↔ y = 1 by decide) _ |>.trans (indicator_one K L x)

theorem supported_iff (S : Set (σ → Bool)) :
    SupportedBy (inputs B) S ↔ ∃ i, ∀ x ∈ S, ∀ l ∈ B i, x l.1 ≠ l.2 := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,fun x hx => (nonzero _ _).mp (h x hx)⟩
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,rfl⟩,fun x hx => (nonzero _ _).mpr (h x hx)⟩

/-- Count distinct nonzero product functions across the whole proof. -/
def productCounts (B : I → Finset (σ × Bool)) (w : ℕ) : Set ℕ :=
  {s | ∃ n, ∃ π : ProductProof (SupportedBy (inputs B)) w n, π.used.card = s}

theorem products_minimum [Fintype σ] (hB : ∀ i, (B i).card ≤ w)
    (hm : IsLeast (coreSizes B) u) : IsLeast (productCounts B w) u := by
  let f : I → Func σ := booleanEval ∘ indicator K ∘ B
  have hd : ∀ P ∈ inputs B, P ∈ V σ w := by
    rintro _ ⟨i,rfl⟩
    apply booleanEval_mem_rm
    unfold indicator
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _l ∈ B i, 1 := Finset.sum_le_sum fun l _ => literal_degree K l
      _ ≤ w := by simpa using hB i
  have lower {n} (π : ProductProof (SupportedBy (inputs B)) w n) : u ≤ π.used.card := by
    obtain ⟨T,ht,hc,hs⟩ := π.small_cover
    exact (lower_cover f (fun g x => g x ≠ 0) (fun i => nonzero (B i)) hm ht hc).trans hs
  constructor
  · obtain ⟨U,he,hU⟩ := hm.1
    push Not at hU
    have ht : (↑(U.image f) : Set _) ⊆ inputs B := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact ⟨i,rfl⟩
    have hc (x) : ∃ g ∈ U.image f, g x ≠ 0 := by
      obtain ⟨i,hi,h⟩ := hU x
      exact ⟨f i,Finset.mem_image_of_mem _ hi,(nonzero _ _).mpr h⟩
    obtain ⟨n,π,hπ⟩ := (ProductProof.exact_size (n:=u) hd).mpr
      ⟨U.image f,ht,hc,Finset.card_image_le.trans he.le⟩
    exact ⟨n,π,le_antisymm hπ (lower π)⟩
  · rintro _ ⟨n,π,rfl⟩
    exact lower π

theorem products_optimum [Finite I] [Fintype σ] (hB : ∀ i, (B i).card ≤ w)
    (hu : ¬ ∃ x : σ → Bool, ∀ i, ∃ l ∈ B i, x l.1 = l.2) :
    ∃ u, IsLeast (coreSizes B) u ∧ IsLeast (productCounts B w) u := by
  let _ := Fintype.ofFinite I
  have h : (coreSizes B).Nonempty := ⟨_,Finset.univ,rfl,by simpa using hu⟩
  have hm : IsLeast (coreSizes B) (sInf (coreSizes B)) :=
    ⟨Nat.sInf_mem h,fun _ hv => Nat.sInf_le hv⟩
  exact ⟨_,hm,products_minimum hB hm⟩

/-- One minimum subformula size determines all three proof costs. -/
theorem joint_optimum [Finite I] [Fintype σ] (F : Type) [Field F] [Fact p.Prime]
    [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
    (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    (hB : ∀ i, (B i).card ≤ W)
    (hu : ¬ ∃ x : σ → Bool, ∀ i, ∃ l ∈ B i, x l.1 = l.2) :
    ∃ u, IsLeast (coreSizes B) u ∧
      IsLeast {s | Nonempty (StrictResPC (clause F ∘ B) a s)} (2*u-1) ∧
      IsLeast {s | Nonempty (ResPC (Set.range (indicator F ∘ B)) a s)} (2*u-1) ∧
      ∀ w ≥ W, IsLeast (productCounts B w) u := by
  obtain ⟨u,hm,hs,hr⟩ := equations_optimum F ha hw hB hu
  exact ⟨u,hm,hs,hr,fun _ h => products_minimum (fun i => (hB i).trans h) hm⟩

end Ramsey.Core
