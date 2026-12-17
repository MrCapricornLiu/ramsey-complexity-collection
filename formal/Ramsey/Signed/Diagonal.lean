module
public import Ramsey.Signed.Bipartite

/-! # Applying the matching estimate to unscaled factors -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r t n κ : ℕ}

def diagFactor (R : MatchBits t n) (f : CrossWeight t n) (x y : Side t n)
    (j i : Fin t) : ℝ :=
  if i = j then spin (R j (x j) (y j)) else f i j (x i) (y j)

def diagProduct (R : MatchBits t n) (f : CrossWeight t n) (x y : Side t n) : ℝ :=
  ∏ j, ∏ i, diagFactor R f x y j i

def diagWeight (t : ℕ) : ℝ :=
  ∏ j : Fin t, ∏ i : Fin t, if i = j then (1:ℝ) else 2

theorem diagWeight_bound (s : Scale r n κ) (ht : t ≤ r) :
    0 ≤ diagWeight t ∧ diagWeight t ≤ (κ:ℝ)^t := by
  have h₀ (i j : Fin t) : 0 ≤ (if i = j then (1:ℝ) else 2) := by split <;> norm_num
  have h₂ (i j : Fin t) : (if i = j then (1:ℝ) else 2) ≤ 2 := by split <;> norm_num
  have hj (j : Fin t) : (∏ i : Fin t, if i = j then (1:ℝ) else 2) ≤ κ := by
    apply le_trans (prod_le_prod₀ (fun i _ => h₀ i j) (fun i _ => h₂ i j))
    rw [prod_const,card_univ,Fintype.card_fin]
    exact (pow_le_pow_right₀ (by norm_num) ht).trans s.twor
  constructor
  · exact prod_nonneg fun j _ => prod_nonneg fun i _ => h₀ i j
  · apply le_trans (prod_le_prod₀ (fun j _ => prod_nonneg fun i _ => h₀ i j) (fun j _ => hj j))
    rw [prod_const,card_univ,Fintype.card_fin]

theorem diagProduct_scale (R : MatchBits t n) (f : CrossWeight t n) (x y : Side t n) :
    diagProduct R f x y = diagWeight t *
      diagProduct R (fun i j a b => f i j a b / 2) x y := by
  rw [diagProduct,diagWeight,diagProduct,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i = j
  · simp [diagFactor,h]
  simp [diagFactor,h]
  ring

end

section
variable {r t n κ : ℕ}

theorem Matched.unscale {R : MatchBits t n} (hm : Matched R) (s : Scale r n κ)
    (hk : κ = unitScale n) (ht : t ≤ r)
    (g h : Side t n → ℝ) (f : CrossWeight t n)
    (hg : ∀ x, |g x| ≤ (κ:ℝ)^t) (hh : ∀ y, |h y| ≤ (κ:ℝ)^t)
    (hf : ∀ i j a b, |f i j a b| ≤ 2) :
    |𝔼 x, 𝔼 y, g x * h y * diagProduct R f x y| ≤ (tiny κ 29)^t := by
  let C := (κ:ℝ)^t
  let D := C*C*diagWeight t
  let g' (x) := g x / C
  let h' (y) := h y / C
  let f' (i j) (a b) := f i j a b / 2
  have hc : 0 < C := pow_pos s.k0 _
  have hg' (x) : |g' x| ≤ 1 := by
    rw [show g' x = g x / C by rfl, abs_div, abs_of_pos hc,div_le_one hc]
    exact hg x
  have hh' (y) : |h' y| ≤ 1 := by
    rw [show h' y = h y / C by rfl, abs_div, abs_of_pos hc,div_le_one hc]
    exact hh y
  have hf' (i j) (a b) : |f' i j a b| ≤ 1 := by
    rw [show f' i j a b = f i j a b / 2 by rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_le_one (by norm_num)]
    exact hf _ _ _ _
  have hm' : |𝔼 x, 𝔼 y, g' x * h' y * diagProduct R f' x y| ≤ stepSize n ^ t :=
    hm g' h' f' hg' hh' (fun i j _ => hf' i j)
  have he (x y : Side t n) :
      g x * h y * diagProduct R f x y = D * (g' x * h' y * diagProduct R f' x y) := by
    rw [diagProduct_scale]
    change g x * h y * (diagWeight t * diagProduct R f' x y) = _
    unfold D g' h'
    field_simp
  simp_rw [he,← mul_expect]
  obtain ⟨hd₀,hd⟩ := diagWeight_bound s ht
  have hd' : 0 ≤ D := mul_nonneg (mul_nonneg hc.le hc.le) hd₀
  rw [abs_mul,abs_of_nonneg hd']
  apply le_trans (mul_le_mul_of_nonneg_left hm' hd')
  rw [step_eq,← hk]
  have hcost : D ≤ ((κ:ℝ)^3)^t := by
    apply le_trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hc.le hc.le))
    unfold C
    rw [← pow_mul,← pow_add,← pow_add,show t+t+t=3*t by omega]
  apply le_trans (mul_le_mul_of_nonneg_right hcost (pow_nonneg (s.tiny_pos _).le _))
  rw [← mul_pow,show (32:ℕ) = 3+29 by decide,s.pay]

end

section
variable {r n t κ : ℕ}

theorem rectangle_split {A B C D : Finset (Fin r)} (ha : C ⊆ A) (hb : D ⊆ B)
    (f : Edge r → ℝ) :
    (∏ e ∈ A ×ˢ B, f e) =
      (∏ e ∈ (A \ C) ×ˢ (B \ D), f e) *
      (((∏ e ∈ C ×ˢ (B \ D), f e) * (∏ e ∈ (A \ C) ×ˢ D, f e)) * ∏ e ∈ C ×ˢ D, f e) := by
  simp only [prod_product]
  rw [← prod_sdiff ha]
  have h (i : Fin r) : (∏ j ∈ B, f (i,j)) =
      (∏ j ∈ B \ D, f (i,j)) * ∏ j ∈ D, f (i,j) := (prod_sdiff hb).symm
  simp only [h,prod_mul_distrib]
  ring

theorem used_prod {p q : Fin t → Fin r} (hp : Injective p) (hq : Injective q)
    (f : Edge r → ℝ) :
    (∏ e ∈ used p ×ˢ used q, f e) = ∏ j, ∏ i, f (p i,q j) := by
  rw [prod_product,used,used,prod_image hp.injOn]
  simp_rw [prod_image hq.injOn]
  rw [Finset.prod_comm]

theorem box_bound (s : Scale r n κ) (A B : Finset (Fin r))
    (hc : A.card*B.card ≤ r*t) (f : Edge r → ℝ) (hf : ∀ e, |f e| ≤ 2) :
    |∏ e ∈ A ×ˢ B, f e| ≤ (κ:ℝ)^t := by
  rw [abs_prod]
  apply le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hf i))
  rw [prod_const,card_product]
  apply le_trans (pow_le_pow_right₀ (by norm_num) hc)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) s.twor _

theorem SideOK.sub {ω : Bits r n} {b : Bool} {A : Finset (Fin r)}
    {p : Fin t → Fin r} {X : Side r n} {x : Side t n}
    (h : SideOK ω b A (extend p x X)) : SideOK ω b (A \ used p) X := by
  intro i hi j hj hn
  have hh := h i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 hn
  rwa [used_out hi,used_out hj] at hh

end


end Ramsey.Signed
