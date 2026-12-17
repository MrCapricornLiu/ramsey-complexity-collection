module
public import Ramsey.Core.BranchSplit
public import Ramsey.Core.Exact

@[expose] public section

/-! # Exact semantic proof size after removing one selector variable

The width condition applies after deleting the selector literals from
each clause. Clauses omitting the selector are shared between the two
branches. A clause with both selector signs is tautological and unused.
-/

noncomputable section
open scoped Classical
open Module (finrank)
namespace Ramsey

variable {σ I : Type} {B : I → Finset (σ × Bool)} {a n p W u : ℕ}

namespace StrictResPC

/-- Original CNF leaves and consequences of single inputs give equivalent
proofs at each node count, whenever literals meet the degree bound. -/
theorem cnf_iff (F : Type) [Field F] (ha : 1 ≤ a) :
    Nonempty (StrictResPC (clause F ∘ B) a n) ↔
      Nonempty (ResPC (Set.range (indicator F ∘ B)) a n) := by
  have hp (i) (x) : falsifies ((clause F ∘ B) i) x ↔
      booleanEval ((indicator F ∘ B) i) x = 1 :=
    (falsifies_clause F _ _).trans (indicator_one F _ _).symm
  constructor
  · rintro ⟨π⟩
    exact ⟨π.toResPC hp⟩
  · rintro ⟨π⟩
    apply π.strengthen _ (fun i x => (hp i x).mpr)
    intro i
    simp only [Function.comp_apply,clause,Finset.forall_mem_image]
    exact fun l _ => (literal_degree F l).trans ha

end StrictResPC

namespace Core

open StrictResPC (clause indicator indicator_one indicator_bit_clause falsifies_clause)

variable [DecidableEq σ] (F : Type) [Field F] [Fact p.Prime] [Algebra (ZMod p) F]
  [FiniteDimensional (ZMod p) F]

/-- A cover by U gives at most 2|U|−1 nodes. Each clause can contain W
literals on variables other than y, whether or not it contains y itself. -/
theorem branch_cover (y : σ) (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    (hB : ∀ i, ((B i).filter fun l => l.1 ≠ y).card ≤ W)
    {U : Finset I} (hc : ∀ x : σ → Bool, ∃ i ∈ U, ∀ l ∈ B i, x l.1 ≠ l.2) :
    ∃ n, n+1 ≤ 2 * U.card ∧ Nonempty (StrictResPC (clause F ∘ B) a n) ∧
      Nonempty (ResPC (Set.range (indicator F ∘ B)) a n) := by
  let D := U.filter fun i => ∀ c : Bool, (y,c) ∉ B i
  let T (c : Bool) := (U \ D).filter fun i => (y,c) ∉ B i
  let P (i : I) := indicator F ((B i).filter fun l => l.1 ≠ y)
  let A := Set.range (indicator F ∘ B)
  have he (i) : Encoded (P i) a := (indicator_bit_clause F (hB i)).encode ha hw
  have ev (i) (x : σ → Bool) : booleanEval (P i) x = 1 ↔
      ∀ l ∈ B i, l.1 ≠ y → x l.1 ≠ l.2 := by
    simp [P,indicator_one]
  have full (i) (x : σ → Bool) : (∀ l ∈ B i, x l.1 ≠ l.2) ↔
      booleanEval (P i) x = 1 ∧ (y,x y) ∉ B i := by
    rw [ev]
    constructor
    · intro h
      exact ⟨fun l hl _ => h l hl,fun hl => h _ hl rfl⟩
    · rintro ⟨h,hy⟩ ⟨z,b⟩ hl
      by_cases hz : z = y
      · subst z
        exact fun hb => hy (show (y,x y) ∈ B i by rw [show x y = b from hb]; exact hl)
      · exact h _ hl hz
  have fixed (i) (_ : i ∈ D) (x : σ → Bool) (c : Bool)
      (h : booleanEval (P i) (Function.update x y c) = 1) : booleanEval (P i) x = 1 := by
    refine (ev i x).mpr fun l hl hy => ?_
    simpa only [Function.update_of_ne hy] using (ev i _).mp h l hl hy
  have common (i) (hi : i ∈ D) : ∃ p ∈ A, ∀ x, booleanEval (P i) x = 1 →
      booleanEval p x = 1 := by
    refine ⟨indicator F (B i),⟨i,rfl⟩,fun x hx => (indicator_one F _ _).mpr ?_⟩
    exact (full i x).mpr ⟨hx,(Finset.mem_filter.mp hi).2 _⟩
  have guarded (c) (i) (hi : i ∈ T c) : ∃ p ∈ A, ∀ x, x y = c →
      booleanEval (P i) x = 1 → booleanEval p x = 1 := by
    refine ⟨indicator F (B i),⟨i,rfl⟩,fun x hy hx => (indicator_one F _ _).mpr ?_⟩
    exact (full i x).mpr ⟨hx,by rw [hy]; exact (Finset.mem_filter.mp hi).2⟩
  have cover (x : σ → Bool) : (∃ i ∈ D, booleanEval (P i) x = 1) ∨
      ∃ i ∈ T (x y), booleanEval (P i) x = 1 := by
    obtain ⟨i,hi,h⟩ := hc x
    obtain ⟨hP,hy⟩ := (full i x).mp h
    by_cases hd : i ∈ D
    · exact .inl ⟨i,hd,hP⟩
    · exact .inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hd⟩,hy⟩,hP⟩
  have disj : Disjoint (T false) (T true) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨hu,hd⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1
    apply hd
    refine Finset.mem_filter.mpr ⟨hu,?_⟩
    rintro (_|_)
    · exact (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hj).2
  have sub : T false ∪ T true ⊆ U \ D :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hs : D ⊆ U := Finset.filter_subset _ _
  have hcount := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,Finset.card_sdiff_of_subset hs] at hcount
  have hd := Finset.card_le_card hs
  obtain ⟨n,hn,hπ⟩ := ResPC.selector_cover y ha P D T he fixed common guarded cover
  exact ⟨n,by omega,(StrictResPC.cnf_iff F ha).mpr hπ,hπ⟩

/-- The optimum for both input conventions remains 2u−1 when all
clauses have width at most W after removing a common selector. -/
theorem branch_optimum (y : σ) (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    (hB : ∀ i, ((B i).filter fun l => l.1 ≠ y).card ≤ W)
    (hm : IsLeast (coreSizes B) u) :
    IsLeast {s | Nonempty (StrictResPC (clause F ∘ B) a s)} (2*u-1) ∧
      IsLeast {s | Nonempty (ResPC (Set.range (indicator F ∘ B)) a s)} (2*u-1) := by
  have lower {s} (h : Nonempty (StrictResPC (clause F ∘ B) a s)) : 2*u-1 ≤ s := by
    obtain ⟨π⟩ := h
    obtain ⟨V,hV,hsize⟩ := π.small_cover (P := indicator F ∘ B) (fun i x =>
      (falsifies_clause F _ _).trans (indicator_one F _ _).symm)
    have hv : V.card ∈ coreSizes B := by
      refine ⟨V,rfl,?_⟩
      push Not
      intro x
      obtain ⟨i,hi,hx⟩ := hV x
      exact ⟨i,hi,(falsifies_clause F _ _).mp hx⟩
    have := hm.2 hv
    omega
  obtain ⟨U,hU,hu⟩ := hm.1
  push Not at hu
  obtain ⟨n,hn,hπ,hρ⟩ := branch_cover F y ha hw hB hu
  have hn' : n = 2*u-1 := by have := lower hπ; omega
  subst n
  exact ⟨⟨hπ,fun _ h => lower h⟩,⟨hρ,fun _ h => lower ((StrictResPC.cnf_iff F ha).mpr h)⟩⟩

end Core
end Ramsey
