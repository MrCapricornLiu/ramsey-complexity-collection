module
public import Ramsey.Signed.Restriction

/-! # Character averages and the marked-edge expansion -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
theorem restricted_expand {I : Type} [DecidableEq I] {S U : Finset I} (h : U ⊆ S)
    (f g : I → ℝ) :
    (∏ e ∈ S, if e ∈ U then f e + g e else g e) =
      ∑ H ∈ U.powerset, ∏ e ∈ S, if e ∈ H then f e else g e := by
  rw [← prod_sdiff h]
  have h₁ : (∏ e ∈ S \ U, if e ∈ U then f e + g e else g e) =
      ∏ e ∈ S \ U, g e :=
    prod_congr rfl fun _ he => ite_eq_right (mem_sdiff.mp he).2
  have h₂ : (∏ e ∈ U, if e ∈ U then f e + g e else g e) =
      ∏ e ∈ U, (f e + g e) :=
    prod_congr rfl fun _ he => ite_eq_left he
  rw [h₁,h₂,prod_add,mul_sum]
  apply sum_congr rfl
  intro H hH
  have hh := mem_powerset.mp hH
  rw [← prod_sdiff h (f:=fun e => if e ∈ H then f e else g e)]
  congr 1
  · exact prod_congr rfl fun _ he =>
      (ite_eq_right (fun hm => (mem_sdiff.mp he).2 (hh hm))).symm
  rw [← prod_sdiff hh (f:=fun e => if e ∈ H then f e else g e),mul_comm]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun _ he => (ite_eq_right (mem_sdiff.mp he).2).symm)
    (prod_congr rfl fun _ he => (ite_eq_left he).symm)

variable {r n d : ℕ}

def realBit (ω : Bits r n) (e : Edge r) (x y : Fin n) : ℝ := cross ω e.1 e.2 x y

def baseCell (ω : Bits r n) (T : Tables r n d) (E : Finset (Edge r)) (u : Dual d)
    (e : Edge r) (x y : Fin n) : ℝ :=
  if e ∈ E then chi u (T e.1 e.2 x y) - realBit ω e x y
    else mark ((graph ω).Adj (left e.1 x) (right e.2 y))

def cell (ω : Bits r n) (T : Tables r n d) (E H : Finset (Edge r)) (u : Dual d)
    (e : Edge r) (x y : Fin n) : ℝ :=
  if e ∈ H then realBit ω e x y else baseCell ω T E u e x y

def factorAt (ω : Bits r n) (T : Tables r n d) (E H : Finset (Edge r))
    (u : Dual d) (X Y : Side r n) (e : Edge r) : ℝ :=
  cell ω T E H u e (X e.1) (Y e.2)

def integrand (ω : Bits r n) (T : Tables r n d) (A B : Finset (Fin r))
    (E H : Finset (Edge r)) (u : Dual d) (X Y : Side r n) : ℝ :=
  mark (SideOK ω false A X) * mark (SideOK ω true B Y) *
    ∏ e ∈ A ×ˢ B, factorAt ω T E H u X Y e

def Zpart (ω : Bits r n) (T : Tables r n d) (A B : Finset (Fin r))
    (E H : Finset (Edge r)) : ℝ :=
  𝔼 u, 𝔼 X, 𝔼 Y, integrand ω T A B E H u X Y

def Z (ω : Bits r n) (T : Tables r n d) (A B : Finset (Fin r)) (E : Finset (Edge r)) : ℝ :=
  Zpart ω T A B E ∅

end

section
variable {r n d : ℕ} {ω : Bits r n} {T : Tables r n d}

theorem mark_one (P : Prop) : mark P ≤ 1 := by
  by_cases h : P <;> simp [h]

theorem bit_present (ω : Bits r n) (e : Edge r) (x y : Fin n) :
    realBit ω e x y = if (graph ω).Adj (left e.1 x) (right e.2 y) then 1 else -1 := by
  simp only [realBit,cross,spin,cross_edge]

theorem Tests.cell_eq (ht : Tests (graph ω) d T) (E : Finset (Edge r)) (u : Dual d)
    (e : Edge r) (x y : Fin n) :
    baseCell ω T E u e x y =
      mark ((graph ω).Adj (left e.1 x) (right e.2 y) ↔ e ∉ E) *
        (if e ∈ E then 1+chi u (T e.1 e.2 x y) else 1) := by
  by_cases h : (graph ω).Adj (left e.1 x) (right e.2 y)
  · have he := ht.1 _ _ _ _ h
    by_cases hm : e ∈ E <;> simp [baseCell,bit_present,h,he,hm]
  · by_cases hm : e ∈ E <;> simp [baseCell,bit_present,h,hm,add_comm]

theorem Tests.cell_nonneg (ht : Tests (graph ω) d T) (E : Finset (Edge r)) (u : Dual d)
    (e : Edge r) (x y : Fin n) : 0 ≤ baseCell ω T E u e x y := by
  rw [ht.cell_eq]
  apply mul_nonneg (mark_nonneg _)
  split
  · linarith [(abs_le.mp (chi_abs u (T e.1 e.2 x y)).le).1]
  exact zero_le_one

theorem cell_bound (ω : Bits r n) (T : Tables r n d) (E H : Finset (Edge r))
    (u : Dual d) (e : Edge r) (x y : Fin n) :
    |cell ω T E H u e x y| ≤ 2 := by
  have he : |realBit ω e x y| = 1 := abs_spin _
  rw [cell]
  split
  · rw [he]; norm_num
  rw [baseCell]
  split
  · apply le_trans (abs_sub _ _); rw [chi_abs,he]; norm_num
  · rw [abs_of_nonneg (mark_nonneg _)]
    exact le_trans (mark_one _) (by norm_num)

theorem Tests.integrand_nonneg (ht : Tests (graph ω) d T)
    (A B : Finset (Fin r)) (E : Finset (Edge r)) (u : Dual d) (X Y : Side r n) :
    0 ≤ integrand ω T A B E ∅ u X Y := by
  refine mul_nonneg (mul_nonneg (mark_nonneg _) (mark_nonneg _)) (prod_nonneg ?_)
  intro e _
  simpa only [factorAt,cell,notMem_empty,↓reduceIte] using
    ht.cell_nonneg E u e (X e.1) (Y e.2)

end

section
variable {r n d κ : ℕ} {ω : Bits r n} {T : Tables r n d}

def Outside (ω : Bits r n) (A B : Finset (Fin r)) (E : Finset (Edge r))
    (X Y : Side r n) : Prop :=
  ∀ e ∈ A ×ˢ B, e ∈ E ∨ Present ω X Y e

theorem Tests.expand_one (ht : Tests (graph ω) d T) (A B : Finset (Fin r))
    (E : Finset (Edge r)) (u : Dual d) (X Y : Side r n) {e : Edge r} (he : e ∈ A ×ˢ B) :
    (if e ∈ focus A B E then
        realBit ω e (X e.1) (Y e.2) + baseCell ω T E u e (X e.1) (Y e.2)
      else baseCell ω T E u e (X e.1) (Y e.2)) =
      mark (e ∈ E ∨ Present ω X Y e) * chi u (assigned T X Y e) := by
  by_cases hm : e ∈ E
  · simp [focus,he,hm,baseCell,assigned]
  by_cases hp : Present ω X Y e
  · rw [ht.zero hp]
    simp only [focus,mem_inter,he,hm,true_and,false_or,↓reduceIte,chi_zero,mul_one,
      baseCell,Present]
  · unfold Present at hp
    simp [focus,hm,baseCell,Present,hp]

theorem Tests.expand_product (ht : Tests (graph ω) d T) (A B : Finset (Fin r))
    (E : Finset (Edge r)) (u : Dual d) (X Y : Side r n) :
    (∑ H ∈ (focus A B E).powerset, ∏ e ∈ A ×ˢ B, factorAt ω T E H u X Y e) =
      mark (Outside ω A B E X Y) * chi u (∑ e ∈ A ×ˢ B, assigned T X Y e) := by
  let f (e : Edge r) := realBit ω e (X e.1) (Y e.2)
  let g (e : Edge r) := baseCell ω T E u e (X e.1) (Y e.2)
  have hs := restricted_expand (focus_sub A B E) f g
  change (∑ H ∈ (focus A B E).powerset, ∏ e ∈ A ×ˢ B, if e ∈ H then f e else g e) = _
  rw [← hs,Outside,← prod_mark,chi_sum,← prod_mul_distrib]
  exact prod_congr rfl fun _ he => ht.expand_one A B E u X Y he

theorem Tests.expand_point [NeZero n] (ht : Tests (graph ω) d T)
    (nbr : Neighbor ω κ) (s : Scale r n κ) (A B : Finset (Fin r))
    (E : Finset (Edge r)) (X Y : Side r n) :
    (𝔼 u, ∑ H ∈ (focus A B E).powerset, integrand ω T A B E H u X Y) =
      mark (Pattern ω A B ∅ X Y) := by
  simp only [integrand,← mul_sum,ht.expand_product,← mul_expect,chi_average]
  by_cases hx : SideOK ω false A X
  · by_cases hy : SideOK ω true B Y
    · rw [ht.restrict nbr s hx hy]
      have ho (h : CrossOK ω A B ∅ X Y) : Outside ω A B E X Y :=
        fun _ he => Or.inr ((across_iff _ _ _ _ _).mp h _ he)
      by_cases hc : CrossOK ω A B ∅ X Y
      · simp [Pattern,hx,hy,hc,ho hc]
      simp [Pattern,hx,hy,hc]
    simp [Pattern,hy]
  simp [Pattern,hx]

end

section
variable {r n d κ : ℕ} {ω : Bits r n} {T : Tables r n d}

theorem Zpart_order (ω : Bits r n) (T : Tables r n d) (A B : Finset (Fin r))
    (E H : Finset (Edge r)) :
    Zpart ω T A B E H = 𝔼 X, 𝔼 Y, 𝔼 u, integrand ω T A B E H u X Y := by
  rw [Zpart,expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem Tests.identity [NeZero n] (ht : Tests (graph ω) d T)
    (nbr : Neighbor ω κ) (s : Scale r n κ) (A B : Finset (Fin r)) (E : Finset (Edge r)) :
    (∑ H ∈ (focus A B E).powerset, Zpart ω T A B E H) = patternProb ω A B ∅ := by
  simp only [Zpart_order,← expect_sum_comm,ht.expand_point nbr s,patternProb]

theorem Tests.residual_eq (ht : Tests (graph ω) d T) (A B : Finset (Fin r))
    (E : Finset (Edge r)) (u : Dual d) (X Y : Side r n) :
    integrand ω T A B E ∅ u X Y =
      mark (Pattern ω A B E X Y) *
        ∏ e ∈ focus A B E, (1 + chi u (assigned T X Y e)) := by
  have he (e : Edge r) :
      factorAt ω T E ∅ u X Y e =
        mark (Present ω X Y e ↔ e ∉ E) * (if e ∈ E then 1+chi u (assigned T X Y e) else 1) := by
    rw [factorAt,cell,ite_eq_right (notMem_empty _)]
    exact ht.cell_eq E u e _ _
  simp only [integrand,he,prod_mul_distrib,prod_mark,← prod_filter,← cross_iff,
    Pattern,mark_and,mul_assoc]
  rw [focus,filter_mem_eq_inter]

theorem Tests.residual_zero (ht : Tests (graph ω) d T) (A B : Finset (Fin r))
    (E : Finset (Edge r)) (X Y : Side r n) :
    integrand ω T A B E ∅ 0 X Y =
      (2:ℝ)^(focus A B E).card * mark (Pattern ω A B E X Y) := by
  rw [ht.residual_eq]
  simp only [zero_chi,prod_const,one_add_one_eq_two,mul_comm]

end

section
variable {r n d : ℕ} {ω : Bits r n} {T : Tables r n d}

theorem Tests.neutral_bound (ht : Tests (graph ω) d T) (A B : Finset (Fin r))
    (E : Finset (Edge r)) :
    (2:ℝ)^(focus A B E).card * patternProb ω A B E ≤ 2^d * Z ω T A B E := by
  let f (u : Dual d) := 𝔼 X, 𝔼 Y, integrand ω T A B E ∅ u X Y
  have hp (u) : 0 ≤ f u :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => ht.integrand_nonneg _ _ _ _ _ _
  have he : f 0 = (2:ℝ)^(focus A B E).card * patternProb ω A B E := by
    simp only [f,ht.residual_zero,← mul_expect,patternProb]
  rw [← he]
  change f 0 ≤ (2:ℝ)^d * 𝔼 u, f u
  rw [Fintype.expect_eq_sum_div_card,card_dual,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity)]
  exact single_le_sum (fun u _ => hp u) (mem_univ 0)

end


end Ramsey.Signed
