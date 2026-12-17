module
public import Ramsey.Signed.Fibers

/-! # A simultaneous large-deviation estimate for short lists -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n κ : ℕ}

structure Lists (r n κ : ℕ) (S : Finset (Fin r)) where
  atCol : Fin r → Side r n → Finset (Fin n)
  short : ∀ j Y, ((atCol j Y).card:ℝ) ≤ (κ:ℝ)^258
  fixed : ∀ j Y Y', (∀ k ∈ S, Y k = Y' k) → atCol j Y = atCol j Y'

variable {S : Finset (Fin r)}

def hits (L : Lists r n κ S) (Y : Side r n) : Finset (Fin r) :=
  univ.filter fun j => j ∉ S ∧ Y j ∈ L.atCol j Y

@[simp] theorem mem_hits {L : Lists r n κ S} {Y : Side r n} {j : Fin r} :
    j ∈ hits L Y ↔ j ∉ S ∧ Y j ∈ L.atCol j Y := by simp [hits]

theorem Lists.stay (L : Lists r n κ S) (j : Fin r) (Y : Side r n)
    {i : Fin r} (hi : i ∉ S) (y : Fin n) : L.atCol j (update Y i y) = L.atCol j Y :=
  L.fixed _ _ _ fun k hk => update_of_ne (fun e : k = i => hi (e ▸ hk)) _ _

theorem hits_update (L : Lists r n κ S) (Y : Side r n) (y : Fin n)
    {i} (hi : i ∉ S) {T : Finset (Fin r)} (ht : i ∉ T) :
    insert i T ⊆ hits L (update Y i y) ↔ T ⊆ hits L Y ∧ y ∈ L.atCol i Y := by
  have he : T ⊆ hits L (update Y i y) ↔ T ⊆ hits L Y := by
    apply forall_congr'
    intro j
    exact forall_congr' fun hj => by
      rw [mem_hits,mem_hits,update_of_ne (fun e : j = i => ht (e ▸ hj)),L.stay _ _ hi]
  rw [insert_subset_iff,he,mem_hits,update_self,L.stay _ _ hi]
  simp [hi,and_comm]

end

section
variable {r n κ : ℕ} [NeZero n] {ω : Bits r n} {P : Side r n → ℝ}
    {S : Finset (Fin r)}

theorem hits_cost (good : Neighbor ω κ) (s : Scale r n κ) (hp : Smooth P κ)
    (L : Lists r n κ S) (T : Finset (Fin r)) :
    (𝔼 Y, mark (T ⊆ hits L Y) * density ω P Y) ≤
      (tiny κ 3000)^T.card * 𝔼 Y, density ω P Y := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (s.tiny_pos _).le)
    by_cases hs : i ∈ S
    · have hb (Y : Side r n) : ¬insert i T ⊆ hits L Y := by simp [insert_subset_iff,hs]
      simp_rw [mark_not (hb _),zero_mul,Fintype.expect_const]
      exact mul_nonneg (s.tiny_pos _).le
        (expect_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (density_nn hp _ _))
    rw [avg_update i,avg_update (f := fun Y => mark (T ⊆ hits L Y) * density ω P Y) i,
      mul_expect]
    refine expect_le_expect fun Y _ => ?_
    have he (y : Fin n) : T ⊆ hits L (update Y i y) ↔ T ⊆ hits L Y := by
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [mem_hits,mem_hits,update_of_ne (fun e : j = i => hi (e ▸ hj)),L.stay _ _ hs]
    simp_rw [hits_update L _ _ hs hi,mark_and,he,mul_assoc,← mul_expect]
    rw [mul_left_comm (tiny κ 3000)]
    exact mul_le_mul_of_nonneg_left (small_fiber good s hp Y i _ (L.short _ _)) (mark_nonneg _)

end

section
variable {r n κ : ℕ}

abbrev Label (r : ℕ) := Fin r × Finset (Fin r)
abbrev Catalog (r n κ : ℕ) := (p : Label r) → Lists r n κ p.2

def height (L : Catalog r n κ) (Y : Side r n) : ℕ :=
  univ.sup fun p => (hits (L p) Y).card

theorem card_hits_le (L : Catalog r n κ) (Y : Side r n) (p : Label r) :
    (hits (L p) Y).card ≤ height L Y := le_sup (f := fun p => (hits (L p) Y).card) (mem_univ p)

def premium (r t : ℕ) : ℝ := ((3:ℝ)^r)^t - 1

theorem premium_nn (r t : ℕ) : 0 ≤ premium r t :=
  sub_nonneg.mpr (one_le_pow₀ (one_le_pow₀ (by norm_num)))

theorem height_pointwise (s : Scale r n κ) (L : Catalog r n κ) (Y : Side r n) :
    ((3:ℝ)^(height L Y))^r ≤
      1 + ∑ p, ∑ T : Finset (Fin r), premium r T.card * mark (T ⊆ hits (L p) Y) := by
  have hin : Nonempty (Fin r) := ⟨⟨0,s.rows⟩⟩
  obtain ⟨p,hp,he⟩ := univ.exists_mem_eq_sup univ_nonempty fun p => (hits (L p) Y).card
  rw [← pow_mul,Nat.mul_comm,pow_mul,add_comm,← sub_le_iff_le_add]
  change premium r (height L Y) ≤ _
  unfold height
  rw [he]
  have hnn (q : Label r) (T : Finset (Fin r)) :
      0 ≤ premium r T.card * mark (T ⊆ hits (L q) Y) :=
    mul_nonneg (premium_nn _ _) (mark_nonneg _)
  apply le_trans _ (single_le_sum (fun q _ => sum_nonneg fun T _ => hnn q T) hp)
  apply le_trans _ (single_le_sum (fun T _ => hnn p T) (mem_univ (hits (L p) Y)))
  simp

end

section
variable {r n κ : ℕ} {ω : Bits r n} {P : Side r n → ℝ}

theorem premium_cost (s : Scale r n κ) (t : ℕ) :
    premium r t * (tiny κ 3000)^t ≤ tiny κ 2998 := by
  by_cases ht : t = 0
  · simpa [ht,premium] using (s.tiny_pos 2998).le
  apply le_trans (mul_le_mul_of_nonneg_right (show premium r t ≤ ((3:ℝ)^r)^t from
    sub_le_self _ (by norm_num)) (pow_nonneg (s.tiny_pos _).le _))
  rw [← mul_pow]
  have he : (3:ℝ)^r * tiny κ 3000 ≤ tiny κ 2998 :=
    s.spend (s.base (by norm_num) (m:=2) (by norm_num)) (by decide)
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (s.tiny_pos _).le) he t).trans ?_
  exact pow_le_of_le_one (s.tiny_pos _).le (s.tiny_bounded _) ht

theorem height_avg [NeZero n] (good : Neighbor ω κ) (s : Scale r n κ) (hp : Smooth P κ)
    (L : Catalog r n κ) :
    (𝔼 Y, ((3:ℝ)^(height L Y))^r * density ω P Y) ≤
      (1 + tiny κ 128) * 𝔼 Y, density ω P Y := by
  apply le_trans (expect_le_expect fun Y _ =>
    mul_le_mul_of_nonneg_right (height_pointwise s L Y) (density_nn hp ω Y))
  simp only [add_mul,one_mul,sum_mul,mul_assoc,expect_add_distrib,expect_sum_comm,← mul_expect]
  apply add_le_add le_rfl
  let D := 𝔼 Y, density ω P Y
  have hd : 0 ≤ D := (density_pos good s hp).le
  have hc (p : Label r) (T : Finset (Fin r)) :
      premium r T.card * (𝔼 Y, mark (T ⊆ hits (L p) Y) * density ω P Y) ≤
        tiny κ 2998 * D := by
    refine (mul_le_mul_of_nonneg_left (hits_cost good s hp _ _) (premium_nn _ _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (premium_cost s _) hd
  apply le_trans (sum_le_sum fun p _ => sum_le_sum fun T _ => hc p T)
  rw [sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul, ← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd
  simp only [Label,card_univ,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply s.spend (a:=3) _ (by decide)
  have := s.k0
  calc
    _ ≤ ((κ:ℝ) * κ) * κ :=
      mul_le_mul (mul_le_mul s.rr s.twor (by positivity) (by positivity))
        s.twor (by positivity) (by positivity)
    _ = _ := by ring

end

section
variable {r n κ : ℕ}

theorem Scale.coeff (s : Scale r n κ) {a b : ℕ} {c : ℝ} (hc : c ≤ κ) (h : b < a) :
    c * tiny κ a ≤ tiny κ b := by
  exact s.spend (a:=1) (by simpa using hc) (by omega)

theorem Scale.one_add_tiny_mul (s : Scale r n κ) {a b c : ℕ} (ha : c < a) (hb : c < b) :
    (1+tiny κ a) * (1+tiny κ b) ≤ 1+tiny κ c := by
  have haa := s.tiny_mono ha
  have hbb := s.tiny_mono hb
  have hab := mul_le_of_le_one_right (s.tiny_pos a).le (s.tiny_bounded b)
  have ht := s.coeff (a:=c+1) (b:=c) (show (3:ℝ) ≤ κ by linarith [s.k64]) (by omega)
  linarith

theorem pow_near_one {x z : ℝ} {t : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (hc : 2*t*x ≤ z) : (1+x)^t ≤ 1+z := by
  have hb : 1-z/2 ≤ (1-x)^t := by
    have hb := one_add_mul_le_pow (show -2 ≤ -x by linarith) t
    rw [← sub_eq_add_neg] at hb
    linarith
  have hs : ((1-x)*(1+x))^t ≤ 1 := by
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [mul_pow] at hs
  have h₁ : 1 ≤ (1-z/2)*(1+z) := by nlinarith
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hb (by positivity)).trans (hs.trans h₁)) (by linarith)

theorem Scale.power_small (s : Scale r n κ) {t a b : ℕ} (ht : t ≤ 2*r) (h : a+2 ≤ b) :
    (1+tiny κ b)^t ≤ 1+tiny κ a := by
  apply pow_near_one (s.tiny_pos _).le (s.tiny_bounded _) (s.tiny_pos _).le (s.tiny_bounded _)
  have ht' : (t:ℝ) ≤ 2*r := by exact_mod_cast ht
  exact s.spend (a:=2) (by nlinarith [s.k64,s.rr]) (by omega)

end

section
variable {r n κ : ℕ}

def bump (L : Catalog r n κ) (Y : Side r n) : ℝ :=
  (3:ℝ)^height L Y + tiny κ 64

theorem bump_ge_one (s : Scale r n κ) (L : Catalog r n κ) (Y : Side r n) :
    1 ≤ bump L Y :=
  le_add_of_le_of_nonneg (one_le_pow₀ (by norm_num)) (s.tiny_pos _).le

theorem bump_avg [NeZero n] {ω : Bits r n} (good : Neighbor ω κ) (s : Scale r n κ)
    {P : Side r n → ℝ} (hp : Smooth P κ) (L : Catalog r n κ) :
    (𝔼 Y, (bump L Y)^r * density ω P Y) ≤
      (1 + tiny κ 32) * 𝔼 Y, density ω P Y := by
  have h (Y : Side r n) : (bump L Y)^r ≤
      (1 + tiny κ 62) * ((3:ℝ)^height L Y)^r := by
    have hc : 1 ≤ (3:ℝ)^height L Y := one_le_pow₀ (by norm_num)
    have hm : bump L Y ≤ (1 + tiny κ 64) * (3:ℝ)^height L Y := by
      rw [bump,add_mul,one_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (s.tiny_pos _).le hc)
    refine (pow_le_pow_left₀ (zero_le_one.trans (bump_ge_one s L _)) hm r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (s.power_small (by omega) (by decide)) (by positivity)
  apply le_trans (expect_le_expect fun Y _ =>
    mul_le_mul_of_nonneg_right (h Y) (density_nn hp ω _))
  simp only [mul_assoc, ← mul_expect]
  apply le_trans (mul_le_mul_of_nonneg_left (height_avg good s hp L)
    (add_nonneg zero_le_one (s.tiny_pos _).le))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.one_add_tiny_mul (by decide) (by decide))
    (density_pos good s hp).le

end


end Ramsey.Signed
