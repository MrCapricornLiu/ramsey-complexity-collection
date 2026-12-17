module
public import Ramsey.Signed.Estimate

/-! # Orthogonality for the test vector and the neutral component -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
abbrev Dual (d : ℕ) := Fin d → ZMod 2

def zSign (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem zSign_add (x y : ZMod 2) : zSign (x+y) = zSign x * zSign y := by
  have hc : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hc x with rfl|rfl <;> rcases hc y with rfl|rfl <;>
    norm_num [zSign]
  decide

variable {d : ℕ}

def chi (u v : Dual d) : ℝ := zSign (u ⬝ᵥ v)

@[simp] theorem chi_abs (u v : Dual d) : |chi u v| = 1 := by
  unfold chi zSign; split <;> simp

@[simp] theorem chi_zero (u : Dual d) : chi u 0 = 1 := by simp [chi,zSign]
@[simp] theorem zero_chi (u : Dual d) : chi 0 u = 1 := by simp [chi,zSign]

theorem chi_add (u v w : Dual d) : chi u (v+w) = chi u v * chi u w := by
  rw [chi,dotProduct_add,zSign_add,chi,chi]

theorem add_chi (u v w : Dual d) : chi (u+v) w = chi u w * chi v w := by
  rw [chi,add_dotProduct,zSign_add,chi,chi]

theorem chi_sum {I : Type} (u : Dual d) (S : Finset I) (v : I → Dual d) :
    chi u (∑ i ∈ S, v i) = ∏ i ∈ S, chi u (v i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi,prod_insert hi,chi_add,ih]

@[simp] theorem card_dual : Fintype.card (Dual d) = 2^d := by
  simp [Dual,ZMod.card]

theorem chi_cancel {v : Dual d} (hv : v ≠ 0) : (∑ u, chi u v) = 0 := by
  have hn : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hn
  let w : Dual d := Pi.single i 1
  have hw : chi w v = -1 := by
    unfold w
    rw [chi,single_dotProduct,one_mul,zSign,ite_eq_right hi]
  have hs := Equiv.sum_comp (Equiv.addRight w) (fun u => chi u v)
  simp only [Equiv.coe_addRight,add_chi,hw,mul_neg_one,sum_neg_distrib] at hs
  linarith

theorem chi_total (v : Dual d) : (∑ u, chi u v) = 2^d * mark (v = 0) := by
  by_cases hv : v = 0
  · simp [hv]
  rw [chi_cancel hv,mark_not hv,mul_zero]

theorem chi_average (v : Dual d) : (𝔼 u, chi u v) = mark (v = 0) := by
  rw [Fintype.expect_eq_sum_div_card,chi_total,card_dual,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

end

section
variable {r n d : ℕ}

def full (ω : Bits r n) : Kernel ω where
  dial := fun i j x y => if ω (crossKey i j x y) then 3 else 0
  b := fun _ _ => 3/2
  g := fun _ _ _ _ => 1/4
  g0 := by intros; norm_num
  g1 := by intros; norm_num
  b2 := by intros; norm_num
  formula := by
    intro i j x y
    cases h : ω (crossKey i j x y) <;> norm_num [digit,cross,spin,h]

def neutral (ω : Bits r n) : Kernel ω where
  dial := fun i j x y => if ω (crossKey i j x y) then 3 else 1
  b := fun _ _ => 1
  g := fun _ _ _ _ => 1/2
  g0 := by intros; norm_num
  g1 := by intros; norm_num
  b2 := by intros; norm_num
  formula := by
    intro i j x y
    cases h : ω (crossKey i j x y) <;> norm_num [digit,cross,spin,h]

theorem chi_cases (u v : Dual d) : chi u v = 1 ∨ chi u v = -1 := by
  unfold chi zSign
  split <;> simp

def signedKernel (ω : Bits r n) (T : Tables r n d) (u : Dual d) : Kernel ω where
  dial := fun i j x y => if ω (crossKey i j x y) then 3 else
    if chi u (T i j x y) = 1 then 1 else 2
  b := fun _ _ => 2
  g := fun i j x y => if ω (crossKey i j x y) then 0 else
    if chi u (T i j x y) = 1 then 1 else 0
  g0 := by intros; split_ifs <;> norm_num
  g1 := by intros; split_ifs <;> norm_num
  b2 := by intros; norm_num
  formula := by
    intro i j x y
    cases h : ω (crossKey i j x y) <;> rcases chi_cases u (T i j x y) with hv|hv <;>
      norm_num [digit,cross,spin,h,hv]

theorem signed_zero (ω : Bits r n) (T : Tables r n d) :
    (signedKernel ω T 0).entry = (neutral ω).entry := by
  ext i j x y
  simp [Kernel.entry,signedKernel,neutral]

end

section
variable {r n d : ℕ} {ω : Bits r n} {T : Tables r n d}

theorem signed_entry (ht : Tests (graph ω) d T) (u : Dual d)
    (i j : Fin r) (x y : Fin n) :
    (signedKernel ω T u).entry i j x y =
      chi u (T i j x y) * (neutral ω).entry i j x y := by
  by_cases h : ω (crossKey i j x y) = true
  · have he := ht.1 i j x y ((cross_edge ω i j x y).mpr h)
    simp [Kernel.entry,signedKernel,neutral,h,he]
  · rcases chi_cases u (T i j x y) with hv|hv <;>
      norm_num [Kernel.entry,signedKernel,neutral,h,hv,digit]

theorem signed_eval (ht : Tests (graph ω) d T) (u : Dual d)
    (X Y : Side r n) :
    evaluate (signedKernel ω T u).entry X Y =
      chi u (∑ i, ∑ j, T i j (X i) (Y j)) * evaluate (neutral ω).entry X Y := by
  simp only [evaluate,signed_entry ht,chi_sum,prod_mul_distrib]

def AllAcross (G : SimpleGraph (Vertex r n)) (X Y : Side r n) : Prop :=
  ∀ i j, G.Adj (left i (X i)) (right j (Y j))

theorem tester_iff {G : SimpleGraph (Vertex r n)} (ht : Tests G d T)
    {X Y : Side r n} (hx : ∀ i i', i ≠ i' → G.Adj (left i (X i)) (left i' (X i')))
    (hy : ∀ j j', j ≠ j' → G.Adj (right j (Y j)) (right j' (Y j'))) :
    (∑ i, ∑ j, T i j (X i) (Y j)) = 0 ↔ AllAcross G X Y := by
  constructor
  · intro h i j
    by_contra hn
    exact ht.2 X Y hx hy ⟨i,j,hn⟩ h
  · intro h
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => ht.1 _ _ _ _ (h i j)

theorem full_eval (ω : Bits r n) (X Y : Side r n) :
    mark (AllAcross (graph ω) X Y) * evaluate (neutral ω).entry X Y =
      evaluate (full ω).entry X Y := by
  by_cases h : AllAcross (graph ω) X Y
  · rw [mark_of h,one_mul]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by
      simp only [Kernel.entry,neutral,full,(cross_edge _ _ _ _ _).mp (h i j),ite_eq_left]
  rw [mark_not h,zero_mul]
  unfold AllAcross at h
  push Not at h
  obtain ⟨i,j,hn⟩ := h
  rw [cross_edge] at hn
  symm
  apply prod_eq_zero (mem_univ i)
  apply prod_eq_zero (mem_univ j)
  simp [Kernel.entry,full,hn,digit]

theorem signed_eval_sum (ht : Tests (graph ω) d T) {X Y : Side r n}
    (hx : XOK ω X) (hy : YOK ω Y) :
    (∑ u, evaluate (signedKernel ω T u).entry X Y) =
      2^d * evaluate (full ω).entry X Y := by
  simp only [signed_eval ht,← sum_mul,chi_total,tester_iff ht hx hy,mul_assoc,full_eval]

end

section
variable {r n d κ : ℕ} {ω : Bits r n} {T : Tables r n d}

theorem signed_sum (ht : Tests (graph ω) d T) :
    (∑ u, score ω (signedKernel ω T u).entry) = 2^d * score ω (full ω).entry := by
  unfold score
  rw [← mul_sum,mul_left_comm]
  congr 1
  rw [← expect_sum_comm,mul_expect]
  apply expect_congr rfl
  intro Y _
  rw [← mul_sum,mul_left_comm]
  by_cases hy : YOK ω Y
  · congr 1
    rw [← expect_sum_comm,mul_expect]
    apply expect_congr rfl
    intro X _
    rw [← mul_sum,mul_left_comm]
    by_cases hx : XOK ω X
    · rw [signed_eval_sum ht hx hy]
    · rw [mark_not hx,zero_mul,zero_mul]
  · rw [mark_not hy,zero_mul,zero_mul]

theorem neutral_le [NeZero n] (good : Regular ω κ) (s : Scale r n κ)
    (ht : Tests (graph ω) d T) :
    score ω (neutral ω).entry ≤ 2^d * score ω (full ω).entry := by
  rw [← signed_sum ht,← signed_zero ω T]
  exact single_le_sum (f:=fun u => score ω (signedKernel ω T u).entry)
    (fun u _ => ((signedKernel ω T u).score_pos good s).le) (mem_univ 0)

theorem Kernel.constant_norm [NeZero n] (K : Kernel ω) (c : ℝ)
    (hc : ∀ i j x y, K.baseline i j x y = c) :
    K.norm = c^(r*r) * (𝔼 Y, mark (YOK ω Y)) := by
  simp only [Kernel.norm,density,Kernel.weight,Kernel.base,hc,prod_const,card_univ,
    Fintype.card_fin,Fintype.expect_const,← expect_mul,← pow_mul]
  ring

theorem neutral_norm [NeZero n] (ω : Bits r n) :
    (neutral ω).norm = (4/3:ℝ)^(r*r) * (full ω).norm := by
  rw [(neutral ω).constant_norm 2 (by intros; norm_num [Kernel.baseline,neutral]),
    (full ω).constant_norm (3/2) (by intros; norm_num [Kernel.baseline,full]),
    ← mul_assoc,← mul_pow]
  norm_num

end


end Ramsey.Signed
