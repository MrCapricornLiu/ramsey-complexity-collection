module
public import Ramsey.Signed.Coherence
public import Ramsey.Signed.Lists

/-! # Few values in each coordinate of the large spectrum -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {I X : Type} [Fintype I] [Fintype X]

theorem avg_abs (f : X → ℝ) : |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  rw [abs_le']
  exact ⟨expect_le_expect fun _ _ => le_abs_self _,
    by rw [← expect_neg_distrib]; exact expect_le_expect fun _ _ => neg_le_abs _⟩

theorem avg_abs_le [Nonempty X] (f : X → ℝ) {z : ℝ} (h : ∀ x, |f x| ≤ z) : |𝔼 x, f x| ≤ z :=
  (avg_abs f).trans ((expect_le_expect (s := univ) fun x _ => h x).trans_eq
    (Fintype.expect_const z))

def orient (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

@[simp] theorem orient_abs (v : ℝ) : |orient v| = 1 := by unfold orient; split <;> simp

theorem orient_mul (v : ℝ) : orient v * v = |v| := by
  unfold orient
  split
  · rw [one_mul,abs_of_nonneg ‹_›]
  · rw [neg_mul,one_mul,abs_of_neg (by linarith)]

theorem bessel_upper [Nonempty X] (w : I → X → ℝ) (a : I → ℝ) {η : ℝ} (he : 0 ≤ η)
    (ha : ∀ i, |a i| = 1) (hw : ∀ i x, |w i x| = 1)
    (hq : ∀ i j, i ≠ j → |𝔼 x, w i x * w j x| ≤ η) :
    (𝔼 x, (∑ i, a i * w i x)^2) ≤ Fintype.card I * (1 + (Fintype.card I : ℝ) * η) := by
  have hij (i j : I) :
      (𝔼 x, a i * w i x * (a j * w j x)) ≤ (if i = j then 1 else 0) + η := by
    rw [show (fun x => a i * w i x * (a j * w j x)) =
      (fun x => (a i * a j) * (w i x * w j x)) by ext; ring,← mul_expect]
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul,ha,ha,one_mul,one_mul]
    split
    · apply le_trans _ (le_add_of_nonneg_right he)
      exact avg_abs_le _ (fun _ => by simp [abs_mul,hw])
    simpa only [zero_add] using hq i j ‹_›
  simp only [pow_two,sum_mul_sum,expect_sum_comm]
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hij i j)
  simp only [sum_add_distrib,Fintype.sum_ite_eq,sum_const,card_univ,nsmul_eq_mul,mul_add,le_refl]

end

section
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]

theorem corr_square (g A : X → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 x, g x * A x)^2 ≤ 𝔼 x, A x ^ 2 := by
  let c := 𝔼 x, g x * A x
  have h (x : X) : (2*c)*(g x * A x) ≤ A x ^ 2 + c^2 := by
    have hx : g x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hg x)
    nlinarith [sq_nonneg (A x - c * g x),
      mul_le_mul_of_nonneg_left hx (sq_nonneg c)]
  have hh := expect_le_expect (s := univ) (fun x _ => h x)
  rw [← mul_expect, expect_add_distrib,Fintype.expect_const] at hh
  unfold c at hh
  linarith

theorem bessel_bound (g : X → ℝ) (w : I → X → ℝ) {τ η : ℝ} (he : 0 ≤ η) (ht : 0 ≤ τ)
    (hg : ∀ x, |g x| ≤ 1) (hw : ∀ i x, |w i x| = 1)
    (hq : ∀ i j, i ≠ j → |𝔼 x, w i x * w j x| ≤ η)
    (hb : ∀ i, τ ≤ |𝔼 x, g x * w i x|) :
    ((Fintype.card I:ℝ) * τ)^2 ≤ Fintype.card I * (1 + (Fintype.card I : ℝ) * η) := by
  let a (i : I) := orient (𝔼 x, g x * w i x)
  let A (x : X) := ∑ i, a i * w i x
  have h (i : I) : τ ≤ 𝔼 x, g x * (a i * w i x) := by
    simp only [mul_left_comm (g _) (a i),← mul_expect,a,orient_mul]
    exact hb i
  have hle : (Fintype.card I : ℝ)*τ ≤ 𝔼 x, g x * A x := by
    simp only [A,mul_sum,expect_sum_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => h i)
  exact (pow_le_pow_left₀ (by positivity) hle _).trans
    ((corr_square g A hg).trans (bessel_upper w a he (fun _ => orient_abs _) hw hq))

end

section
variable {r n κ : ℕ}

theorem bessel_size (s : Scale r n κ) {m : ℝ} (hm : 0 ≤ m)
    (hb : (m * tiny κ 128)^2 ≤ m * (1 + m * tiny κ 512)) :
    m ≤ 2 * (κ:ℝ)^256 := by
  have hk := s.k0
  rcases hm.eq_or_lt with hh|hh
  · rw [← hh]; positivity
  rw [mul_pow,tiny_pow,show (128:ℕ)*2 = 256 by decide,pow_two,mul_assoc] at hb
  have hd := le_of_mul_le_mul_left hb hh
  have he := s.coeff (a:=512) (b:=256) s.k2 (by decide)
  have hc : m * tiny κ 256 ≤ 2 := by linarith [mul_le_mul_of_nonneg_left he hm]
  rwa [tiny, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at hc

def projection (ω : Bits r n) (κ : ℕ) (i : Fin r) (F : Finset (Edge r))
    (j : Fin r) (B : Finset (Fin r)) (g : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun y => ∃ X Y : Side r n, Y j = y ∧
    tiny κ 128 < |𝔼 x, g x * rowWord ω i F B X Y x|

theorem projection_size [NeZero n] {ω : Bits r n} (good : Coherent ω κ)
    (s : Scale r n κ) (i : Fin r) (F : Finset (Edge r))
    {j : Fin r} {B : Finset (Fin r)} (hj : j ∈ B)
    {g : Fin n → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ((projection ω κ i F j B g).card:ℝ) ≤ 2 * (κ:ℝ)^256 := by
  let E := projection ω κ i F j B g
  have he (y : E) : ∃ X Y : Side r n, Y j = y ∧
      tiny κ 128 < |𝔼 x, g x * rowWord ω i F B X Y x| :=
    (mem_filter.mp y.property).2
  choose X Y hy hb using he
  let w (y : E) (x : Fin n) := rowWord ω i F B (X y) (Y y) x
  have hq (u v : E) (h : u ≠ v) : |𝔼 x, w u x * w v x| ≤ tiny κ 512 :=
    good i F B _ _ _ _ ⟨j,hj,by rw [hy,hy]; exact Subtype.val_injective.ne h⟩
  have ha := bessel_bound g w (s.tiny_pos 512).le (s.tiny_pos 128).le hg
    (fun _ _ => abs_rowWord _ _ _ _ _ _ _) hq (fun y => (hb y).le)
  rw [Fintype.card_coe] at ha
  exact bessel_size s (by positivity) ha

end

section
variable {r n κ : ℕ}

def projections (ω : Bits r n) (κ : ℕ) (i : Fin r) (F : Finset (Edge r))
    (j : Fin r) (g : Fin n → ℝ) : Finset (Fin n) :=
  (univ.filter fun B : Finset (Fin r) => j ∈ B).biUnion
    fun B => projection ω κ i F j B g

theorem projections_size [NeZero n] {ω : Bits r n} (good : Coherent ω κ)
    (s : Scale r n κ) (i : Fin r) (F : Finset (Edge r))
    (j : Fin r) {g : Fin n → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ((projections ω κ i F j g).card:ℝ) ≤ (κ:ℝ)^258 := by
  let B := univ.filter fun B : Finset (Fin r) => j ∈ B
  have he : B.card ≤ κ := by
    have h := card_le_univ B
    rw [Fintype.card_finset,Fintype.card_fin] at h
    exact h.trans s.rk
  have hs (A) (ha : A ∈ B) : (projection ω κ i F j A g).card ≤ 2 * κ^256 := by
    exact_mod_cast projection_size good s i F (mem_filter.mp ha).2 hg
  have hcard : (projections ω κ i F j g).card ≤ κ^258 := by
    apply le_trans (card_biUnion_le_card_mul _ _ _ hs)
    calc
      _ ≤ κ * (κ * κ^256) :=
        Nat.mul_le_mul he (Nat.mul_le_mul_right _ (le_trans (by decide) s.large))
      _ = _ := by rw [← mul_assoc,← pow_two,← pow_add]
  exact_mod_cast hcard

theorem projections_mem {ω : Bits r n} {i : Fin r} {F : Finset (Edge r)}
    {j : Fin r} {g : Fin n → ℝ} {B : Finset (Fin r)} {X Y : Side r n}
    (hj : j ∈ B) (h : tiny κ 128 < |𝔼 x, g x * rowWord ω i F B X Y x|) :
    Y j ∈ projections ω κ i F j g :=
  mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hj⟩,
    mem_filter.mpr ⟨mem_univ _,X,Y,rfl,h⟩⟩

end


end Ramsey.Signed
