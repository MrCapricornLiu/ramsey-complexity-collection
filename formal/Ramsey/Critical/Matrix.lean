module
public import Ramsey.Critical.Columns
public import Ramsey.Critical.Price

/-! # The strict optimum expressed using the matrix of evaluations -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule
namespace Ramsey.Critical
open Parity (K Func Point Space V)

variable {σ : Type}

/-- Minimize only over actual covers of the cube by original inputs.
For each cover use the critical exponent computed in any row basis. -/
def MatrixPrices (A : Set (Func σ)) : Set ℕ :=
  {s | ∃ (B : Finset (Func σ)) (d : ℕ),
    (↑B : Set (Func σ)) ⊆ A ∧ (∀ x, ∃ f ∈ B, f x ≠ 0) ∧
    (∀ (ι : Type) [Fintype ι] (b : Basis ι K (span K (↑B : Set (Func σ)))),
      IsLeast (ColumnNumbers b) d) ∧
    finrank K (span K (↑B : Set (Func σ))) + d / 2 = s}

variable [Fintype σ] {A : Set (Func σ)} {s w : ℕ}

theorem matrix_price_le (h : s ∈ Prices A) :
    ∃ t ∈ MatrixPrices A, t ≤ s := by
  obtain ⟨B,T,hb,ht,rfl⟩ := h
  let I := span K (↑B : Set (Func σ))
  have hh (x) : ∃ f ∈ I, f x ≠ 0 := by
    obtain ⟨f,hf,hx⟩ := ht.2 x
    exact ⟨f,ht.1 f hf,hx⟩
  obtain ⟨n,_,_,hn,hc⟩ := cover_solution σ I hh
  have he : n ≤ T.card := hn.2 ⟨T,ht,rfl⟩
  exact ⟨_,⟨B,n,hb,covered ht,hc,rfl⟩,Nat.add_le_add_left (Nat.div_le_div_right he) _⟩

theorem matrix_price_mem (h : s ∈ MatrixPrices A) : s ∈ Prices A := by
  obtain ⟨B,d,hb,_,hc,rfl⟩ := h
  let I := span K (↑B : Set (Func σ))
  let _ : Module.Free K I := Module.Free.of_divisionRing K I
  let b := Module.finBasis K I
  have hl := (column_solution σ I _ b d).mpr (hc _ b)
  obtain ⟨T,ht,he⟩ := hl.1
  exact ⟨B,T,hb,ht,by rw [he]⟩

theorem price_by_columns (h : ∀ p ∈ A, p ∈ V σ w) (n : ℕ) :
    IsLeast (Counts A w) n ↔ IsLeast (MatrixPrices A) n := by
  rw [(price σ A w).2 h |>.2 n]
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := matrix_price_le h.1
    have et : t = n := le_antisymm he (h.2 (matrix_price_mem ht))
    exact ⟨et ▸ ht,fun _ hs => h.2 (matrix_price_mem hs)⟩
  intro h
  refine ⟨matrix_price_mem h.1,?_⟩
  intro s hs
  obtain ⟨_,ht,he⟩ := matrix_price_le hs
  exact (h.2 ht).trans he

/-- Existence, the bound for every factor degree, and attainment from the
full input degree onward, all with the same static optimum. -/
theorem full_price (hh : ∀ x, ∃ f ∈ A, f x ≠ 0) :
    ∃ n, IsLeast (MatrixPrices A) n ∧
      (∀ a t, t ∈ Counts A a → n ≤ t) ∧
      (∀ a, (∀ p ∈ A, p ∈ V σ a) → IsLeast (Counts A a) n) := by
  let B := A.toFinite.toFinset
  have he : (↑B : Set (Func σ)) = A := Set.Finite.coe_toFinset _
  have ht : Tests B (span K (↑B : Set (Func σ))) := by
    refine ⟨fun f hf => subset_span hf,?_⟩
    simpa only [← Finset.mem_coe,he] using hh
  have hP : (Prices A).Nonempty := ⟨_,B,B,he.le,ht,rfl⟩
  obtain ⟨n,h⟩ : ∃ n, IsLeast (Prices A) n := ⟨_,hP.isLeast_natFind⟩
  obtain ⟨t,hm,hle⟩ := matrix_price_le h.1
  have heq : t = n := le_antisymm hle (h.2 (matrix_price_mem hm))
  refine ⟨n,⟨heq ▸ hm,fun _ hs => h.2 (matrix_price_mem hs)⟩,?_,?_⟩
  · intro a s hs
    obtain ⟨_,hp,hs'⟩ := (price σ A a).1 s hs
    exact (h.2 hp).trans hs'
  exact fun a ha => ((price σ A a).2 ha |>.2 n).mpr h

end Ramsey.Critical
