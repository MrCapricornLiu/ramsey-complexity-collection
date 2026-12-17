module
public import Ramsey.Guards.Count

/-! # Insertion into a partially specified ordered clique -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

section
variable {h q : ℕ} {I : Type} [LinearOrder I]

/-- A partial ordered clique with prescribed labels. -/
def Fits (f : Addr h → Addr q) (S : Finset I) (x : I → Cell h q) : Prop :=
  (∀ i ∈ S, (x i).z = f (x i).u) ∧
  ∀ i ∈ S, ∀ j ∈ S, i < j → dotProduct (x i).u (x j).w = 0

theorem Fits.restrict {f : Addr h → Addr q} {S T : Finset I}
    {x y : I → Cell h q} (hf : Fits f T x) (hst : S ⊆ T)
    (he : ∀ i ∈ S, y i = x i) : Fits f S y := by
  constructor
  · intro i hi
    rw [he i hi]
    exact hf.1 i (hst hi)
  · intro i hi j hj hij
    rw [he i hi, he j hj]
    exact hf.2 i (hst hi) j (hst hj) hij

def leftSide (S : Finset I) (i : I) := S.filter fun j => j < i
def rightSide (S : Finset I) (i : I) := S.filter fun j => i < j

def pull (v : I → Addr h) (T : Finset I) : Plane h :=
  span K (Set.range fun j : T => v j)

omit [LinearOrder I] in
theorem pull_perp (v : I → Addr h) (T : Finset I) (u : Addr h) :
    u ∈ perp (pull v T) ↔ ∀ j ∈ T, dotProduct (v j) u = 0 := by
  rw [mem_perp]
  constructor
  · intro h j hj
    exact h _ (subset_span ⟨⟨j,hj⟩,rfl⟩)
  · intro h y hy
    refine Submodule.span_induction (p := fun x _ => dotProduct x u = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      exact h j j.property
    · simp
    · intro a b _ _ ha hb
      rw [add_dotProduct, ha, hb, add_zero]
    · intro a b _ hb
      rw [smul_dotProduct, hb, smul_zero]

def earlier (x : I → Cell h q) (S : Finset I) (i : I) : Plane h :=
  pull (fun j => (x j).u) (leftSide S i)

def laterPerp (x : I → Cell h q) (S : Finset I) (i : I) : Plane h :=
  perp (pull (fun j => (x j).w) (rightSide S i))

theorem options {f : Addr h → Addr q} {S : Finset I} {x : I → Cell h q}
    (hf : Fits f S x) (i : I) : earlier x S i ≤ laterPerp x S i := by
  refine span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  apply (pull_perp _ _ _).mpr
  intro k hk
  obtain ⟨hjs,hj⟩ := mem_filter.mp j.property
  obtain ⟨hks,hk⟩ := mem_filter.mp hk
  exact (dotProduct_comm _ _).trans (hf.2 _ hjs _ hks (hj.trans hk))

theorem gap {f : Addr h → Addr q} {S : Finset I} {x : I → Cell h q} (hf : Fits f S x)
    {i : I} (hi : i ∉ S) :
    finrank K (laterPerp x S i) - finrank K (earlier x S i) = h - S.card := by
  have hl : LinearIndependent K (fun j : leftSide S i => (x j).u) := by
    refine triangular _ (fun j => (x j).w) (fun j => (x j).diag) ?_
    exact fun j k hjk => hf.2 _ (mem_filter.mp j.property).1 _
      (mem_filter.mp k.property).1 hjk
  have hr : LinearIndependent K (fun j : rightSide S i => (x j).w) := by
    refine triangular_right (I := ↥(rightSide S i)) (fun j => (x j).u) _ (fun j => (x j).diag) ?_
    exact fun j k hjk => hf.2 _ (mem_filter.mp j.property).1 _
      (mem_filter.mp k.property).1 hjk
  have hr' : rightSide S i = S.filter fun j => ¬ j < i := by
    ext j
    simp only [rightSide, mem_filter]
    exact and_congr_right fun hj => ⟨fun h => not_lt_of_ge h.le, fun h =>
      lt_of_le_of_ne (le_of_not_gt h) (fun e => hi (e ▸ hj))⟩
  have hcard : (leftSide S i).card + (rightSide S i).card = S.card := by
    rw [hr']
    exact card_filter_add_card_filter_not _
  unfold laterPerp earlier pull
  rw [dim_perp, finrank_span_eq_card hr, finrank_span_eq_card hl,
    Fintype.card_coe, Fintype.card_coe]
  omega

end

section
variable {h q : ℕ} {I : Type} [LinearOrder I]

theorem fits_insert {f : Addr h → Addr q} {S : Finset I} {i : I}
    {x y : I → Cell h q} {p : Cell h q}
    (he : ∀ j ∈ S, y j = x j) (hy : y i = p) :
    Fits f (insert i S) y ↔ Fits f S x ∧
      (p.u ∈ laterPerp x S i ∧ p.w ∈ perp (earlier x S i) ∧ p.z = f p.u) := by
  constructor
  · intro h
    have hi := mem_insert_self i S
    refine ⟨h.restrict (subset_insert _ _) (fun j hj => (he j hj).symm), ?_, ?_, ?_⟩
    · apply (pull_perp _ _ _).mpr
      intro j hj
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      rw [dotProduct_comm, ← hy, ← he j hj]
      exact h.2 i hi j (mem_insert_of_mem hj) hij
    · apply (pull_perp _ _ _).mpr
      intro j hj
      obtain ⟨hj,hji⟩ := mem_filter.mp hj
      rw [← hy, ← he j hj]
      exact h.2 j (mem_insert_of_mem hj) i hi hji
    · rw [← hy]
      exact h.1 i hi
  · rintro ⟨h,hu,hw,hz⟩
    constructor
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [hy,hz]
      · rw [he j hj]
        exact h.1 j hj
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl|hjs <;> rcases mem_insert.mp hk with rfl|hks
      · exact (lt_irrefl _ hjk).elim
      · rw [hy, he _ hks, dotProduct_comm]
        exact (pull_perp _ _ _).mp hu _ (mem_filter.mpr ⟨hks,hjk⟩)
      · rw [he _ hjs, hy]
        exact (pull_perp _ _ _).mp hw _ (mem_filter.mpr ⟨hjs,hjk⟩)
      · rw [he _ hjs, he _ hks]
        exact h.2 _ hjs _ hks hjk

def stepProb (h q s : ℕ) : ℝ :=
  ((2:ℝ)^(h-s)-1) / ((2^h-1) * 2^q)

theorem window_avg (hh : 0 < h) (U W : Plane h) (hU : U ≤ W) (f : Addr h → Addr q) :
    (𝔼 p : Cell h q, mark (p.u ∈ W ∧ p.w ∈ perp U ∧ p.z = f p.u)) =
      ((2:ℝ)^(finrank K W - finrank K U)-1) / ((2^h-1) * 2^q) := by
  have := cells_nonempty h q hh
  have hp : (1 : ℝ) < 2^h := one_lt_pow₀ (by norm_num) hh.ne'
  rw [Fintype.expect_eq_sum_div_card, div_eq_div_iff (by positivity) (by positivity)]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← mul_assoc, count_window U W hU f, mul_left_comm 2 _ _, cell_card]
  ring

theorem insertion_avg (hh : 0 < h) (f : Addr h → Addr q)
    {S : Finset I} {i : I} (hi : i ∉ S) (x : I → Cell h q)
    (y : Cell h q → I → Cell h q)
    (he : ∀ p, ∀ j ∈ S, y p j = x j) (hy : ∀ p, y p i = p) :
    (𝔼 p, mark (Fits f (insert i S) (y p))) =
      mark (Fits f S x) * stepProb h q S.card := by
  simp_rw [fun p => fits_insert (f := f) (he p) (hy p), mark_and (Fits f S x)]
  rw [← mul_expect]
  by_cases hs : Fits f S x
  · rw [window_avg hh _ _ (options hs i) f, gap hs hi]
    rfl
  · rw [mark_not hs, zero_mul, zero_mul]

end

section
def mass (h q s : ℕ) : ℝ := ∏ k ∈ range s, stepProb h q k

def overlapWeight (h q : ℕ) : ℝ := 2^(h/2 + q + 1)

theorem step_cost {h s : ℕ} (q : ℕ) (hs : s < h) :
    1 ≤ stepProb h q s * 2^(s+q+1) := by
  have h₀ : (1:ℝ) < 2^h := one_lt_pow₀ (by norm_num) (by omega)
  have hd : (2:ℝ) ≤ 2^(h-s) := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show 1 ≤ h-s by omega)
  unfold stepProb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  calc
    _ ≤ (2:ℝ)^h * 2^q := by gcongr; linarith
    _ = (2:ℝ)^(h-s) * (2^s * 2^q) := by rw [← mul_assoc, ← pow_add _ (h-s) s, Nat.sub_add_cancel hs.le]
    _ ≤ (2*((2:ℝ)^(h-s)-1)) * (2^s * 2^q) := by gcongr; linarith
    _ = _ := by rw [pow_add, pow_add, pow_one]; ring

theorem mass_cost (h q s : ℕ) (hs : s ≤ h) :
    1 ≤ mass h q s * 2^((∑ k ∈ range s, k) + s*(q+1)) := by
  induction s with
  | zero => simp [mass]
  | succ s ih =>
    have hi := ih (by omega)
    have he := step_cost q hs
    rw [show mass h q (s+1) = mass h q s * stepProb h q s by
      exact prod_range_succ _ _]
    rw [sum_range_succ, show (∑ k ∈ range s, k) + s + (s + 1) * (q + 1) =
      (∑ k ∈ range s, k) + s*(q+1) + (s+q+1) by ring, pow_add]
    rw [mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le hi he

theorem mass_pos {h q s : ℕ} (hs : s ≤ h) : 0 < mass h q s := by
  have hp := mass_cost h q s hs
  by_contra! hn
  exact (lt_of_lt_of_le zero_lt_one hp).not_ge
    (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))

theorem mass_weight {h q s : ℕ} (hs : s ≤ h) :
    1 ≤ mass h q s * overlapWeight h q ^ s := by
  refine (mass_cost h q s hs).trans (mul_le_mul_of_nonneg_left ?_ (mass_pos hs).le)
  unfold overlapWeight
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  have h₁ : s-1 ≤ h/2*2 := by omega
  have h₂ := Nat.mul_le_mul_left s h₁
  have h₃ := sum_range_id_mul_two s
  nlinarith

end


end Ramsey.Guards
