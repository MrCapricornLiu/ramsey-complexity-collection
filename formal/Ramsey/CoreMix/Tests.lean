module
public import Ramsey.CoreMix.Goal
public import Ramsey.CoreCost.Split
public import Ramsey.CoreFlow.SetUp

/-! # Enumerating the two families of posterior tests -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix
open ReserveJanson (Distribution)
open CoreLocal

variable {I V : Type} [Fintype I] [Fintype V]

variable {W B U : Table I V} {p : I → V → ℝ}
  {J P F : I → I → ℝ} {x z : I → V} {w : (I → V) → ℝ} {π : I → ℕ}
  {S : Finset I} {i : I} {m a b k C D η Z : ℝ} {s : ℕ}
local notation "n" => Fintype.card I

def shortList (π : I → ℕ) (s : ℕ) : Finset (I × Finset I) :=
  ((univ ×ˢ (univ.filter fun S : Finset I => S.card ≤ s)).filter
    (fun a : I × Finset I => a.1 ∈ a.2ᶜ)).image fun a =>
      (a.1, preceding a.2 a.2ᶜ π a.1)

def longList (I : Type) [Fintype I] : Finset (I × Finset I) :=
  univ.filter (fun a => a.1 ∉ a.2)

theorem short_height (π : I → ℕ) (hs : (Count I s : ℝ) ≤ a) :
    ((shortList π s).card:ℝ) ≤ n * a := by
  have h : (shortList π s).card ≤ n * Count I s := by
    apply le_trans card_image_le
    apply le_trans (card_filter_le _ _)
    rw [card_product,card_univ]
    exact le_rfl
  have h' : ((shortList π s).card:ℝ) ≤ (n:ℝ) * Count I s := by exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_left hs (by positivity))

theorem long_height (I : Type) [Fintype I] :
    ((longList I).card:ℝ) ≤ (Fintype.card I:ℝ) * (2:ℝ)^(Fintype.card I) := by
  have h := card_le_univ (longList I)
  rw [Fintype.card_prod,Fintype.card_finset] at h
  exact_mod_cast h

theorem short_valid (π : I → ℕ) (s : ℕ) :
    ∀ a ∈ shortList π s, a.1 ∉ a.2 := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  exact before_ne disjoint_compl_right π (mem_filter.mp hu).2

theorem short_contains (π : I → ℕ) (hs : S.card ≤ s) (hi : i ∈ Sᶜ) :
    (i,preceding S Sᶜ π i) ∈ shortList π s :=
  mem_image.mpr ⟨(i,S), mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hs⟩⟩,hi⟩,rfl⟩

theorem short_before (π : I → ℕ) (S : Finset I) (i : I) :
    preceding S Sᶜ π i = S ∪ before π univ i := by
  ext j
  by_cases h : j ∈ S <;> simp [h,before,preceding]

omit [Fintype I] [Fintype V] in
theorem bonus_kernel (h : Integral W B) (z : I → V) :
    Kernel (sample B z) := by
  refine ⟨?_,fun _ _ => h.symm _ _ _ _,fun _ _ => (h.bounds _ _ _ _).1⟩
  intro i
  have hm := h.cell i i (z i) (z i)
  simpa [h.wt.diag,sample] using hm

omit [Fintype V] in
theorem short_room (h : Integral W B) (z : I → V) (hl : load (sample B z) (before π univ i) i ≤ a)
    (hs : S.card ≤ s) (ha : a + s ≤ m) :
    load (sample B z) (preceding S Sᶜ π i) i ≤ m := by
  rw [short_before,load]
  let T := before π univ i
  let f := sample B z i
  have h0 := (bonus_kernel h z).lo i
  have h1 : (∑ j ∈ S, f j) ≤ s := by
    apply le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) (fun j _ => (h.bounds i j (z i) (z j)).2.1))
    simpa using (show (S.card:ℝ) ≤ s by exact_mod_cast hs)
  have he : (∑ j ∈ S ∪ T, f j) + ∑ j ∈ S ∩ T, f j = (∑ j ∈ S, f j) + ∑ j ∈ T, f j := sum_union_inter
  change (∑ j ∈ S ∪ T, f j) ≤ m
  change (∑ j ∈ T, f j) ≤ a at hl
  linarith only [ha,h1,hl,he,show 0 ≤ ∑ j ∈ S ∩ T, f j from sum_nonneg fun _ _ => h0 _]

end Ramsey.CoreMix
