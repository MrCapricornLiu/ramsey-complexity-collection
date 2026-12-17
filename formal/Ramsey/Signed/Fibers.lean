module
public import Ramsey.Signed.Neighbors

/-! # Weighted fibers of internally complete tuples -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n κ : ℕ}

def combine (X Y : Side r n) : Pick r n := fun p => if p.1 then Y p.2 else X p.2

def ports (b : Bool) (S : Finset (Fin r)) : Finset (Port r) :=
  S.image fun i => (b,i)

@[simp] theorem mem_ports {b c : Bool} {i : Fin r} {S : Finset (Fin r)} :
    (b,i) ∈ ports c S ↔ c = b ∧ i ∈ S := by simp [ports,and_comm]

def RightFits (ω : Bits r n) (S : Finset (Fin r)) (Y : Side r n) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (graph ω).Adj (right i (Y i)) (right j (Y j))

def Joins (ω : Bits r n) (i : Fin r) (S : Finset (Fin r)) (Y : Side r n) (y : Fin n) : Prop :=
  ∀ j ∈ S, (graph ω).Adj (right i y) (right j (Y j))

theorem right_univ (ω : Bits r n) (Y : Side r n) : RightFits ω univ Y ↔ YOK ω Y := by
  simp [RightFits,YOK]

theorem joins_iff (ω : Bits r n) {i : Fin r} {S : Finset (Fin r)}
    (hi : i ∉ S) (Y : Side r n) (y : Fin n) :
    Joins ω i S Y y ↔
      Links ω (true,i) (ports true S) (combine Y Y) (fun _ => true) y := by
  have he (j : Fin r) (hj : j ∈ S) : (true,i) ≠ (true,j) := by
    intro eq
    have e : i = j := congrArg Prod.snd eq
    exact hi (e.symm ▸ hj)
  constructor
  · intro h p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact (port_edge _ (he j hj) _ _).mp (h j hj)
  · intro h j hj
    exact (port_edge _ (he j hj) _ _).mpr (h _ (mem_ports.mpr ⟨rfl,hj⟩))

theorem right_add (ω : Bits r n) {i : Fin r} {S : Finset (Fin r)}
    (hi : i ∉ S) (Y : Side r n) (y : Fin n) (hs : RightFits ω S Y)
    (hj : Joins ω i S Y y) : RightFits ω (insert i S) (update Y i y) := by
  have he (j) (hj : j ∈ S) : j ≠ i := fun h => hi (h ▸ hj)
  intro a ha b hb hn
  rcases mem_insert.mp ha with h|h₁ <;> rcases mem_insert.mp hb with h'|h₂
  · exact (hn (h.trans h'.symm)).elim
  · subst a
    rw [update_self, update_of_ne (he b h₂)]
    exact hj _ h₂
  · subst b
    rw [update_self, update_of_ne (he a h₁)]
    exact (hj _ h₁).symm
  · rw [update_of_ne (he a h₁), update_of_ne (he b h₂)]
    exact hs _ h₁ _ h₂ hn

theorem Neighbor.right_exists [NeZero n] {ω : Bits r n} (good : Neighbor ω κ)
    (s : Scale r n κ) : ∃ Y, YOK ω Y := by
  have aux (S : Finset (Fin r)) : ∃ Y, RightFits ω S Y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp [RightFits]⟩
    | insert i S hi ih =>
      obtain ⟨Y,hy⟩ := ih
      obtain ⟨y,hj⟩ := good.exists_link s (true,i) (ports true S) (by simp [hi])
        (combine Y Y) (fun _ => true)
      exact ⟨_,right_add ω hi Y y hy ((joins_iff ω hi Y y).mpr hj)⟩
  simpa only [right_univ] using aux univ

end

section
variable {r n κ : ℕ}

def density (ω : Bits r n) (P : Side r n → ℝ) (Y : Side r n) : ℝ :=
  mark (YOK ω Y) * P Y

structure Smooth (P : Side r n → ℝ) (κ : ℕ) : Prop where
  pos : ∀ Y, 0 < P Y
  ratio : ∀ Y i y, P Y ≤ (κ:ℝ)^2 * P (update Y i y)

theorem density_nn {P : Side r n → ℝ} (hp : Smooth P κ) (ω : Bits r n) (Y : Side r n) :
    0 ≤ density ω P Y := mul_nonneg (mark_nonneg _) (hp.pos _).le

theorem density_pos [NeZero n] {ω : Bits r n} (good : Neighbor ω κ)
    (s : Scale r n κ) {P : Side r n → ℝ} (hp : Smooth P κ) :
    0 < 𝔼 Y, density ω P Y := by
  obtain ⟨Y,hy⟩ := good.right_exists s
  rw [Fintype.expect_eq_sum_div_card]
  apply div_pos _ (by positivity)
  exact sum_pos' (fun _ _ => density_nn hp ω _)
    ⟨Y,mem_univ _,by simpa [density,hy] using hp.pos Y⟩

theorem replacement_ok {ω : Bits r n} {Y : Side r n} (i : Fin r) (u y : Fin n)
    (hu : YOK ω (update Y i u)) (hy : Joins ω i (univ.erase i) Y y) :
    YOK ω (update Y i y) := by
  have hs : RightFits ω (univ.erase i) Y := by
    intro j hj k hk hn
    have ha := hu j k hn
    rwa [update_of_ne (mem_erase.mp hj).1,update_of_ne (mem_erase.mp hk).1] at ha
  have h := right_add ω (notMem_erase _ _) Y y hs hy
  rwa [insert_erase (mem_univ _),right_univ] at h

theorem density_cap [NeZero n] {ω : Bits r n} (good : Neighbor ω κ)
    (s : Scale r n κ) {P : Side r n → ℝ} (hp : Smooth P κ)
    (Y : Side r n) (i : Fin r) (u : Fin n) :
    density ω P (update Y i u) ≤
      (κ:ℝ)^5 * 𝔼 y, density ω P (update Y i y) := by
  have hk := s.k0
  by_cases h : YOK ω (update Y i u)
  · have hj : tiny κ 3 ≤ 𝔼 y, mark (Joins ω i (univ.erase i) Y y) := by
      simp_rw [joins_iff ω (notMem_erase i univ)]
      exact good.enough s _ _ (by simp) _ _
    have h₀ (y : Fin n) :
        mark (Joins ω i (univ.erase i) Y y) * P (update Y i u) ≤
          (κ:ℝ)^2 * density ω P (update Y i y) := by
      by_cases hy : Joins ω i (univ.erase i) Y y
      · have hr := hp.ratio (update Y i u) i y
        simpa [hy,density,replacement_ok i u y h hy] using hr
      · rw [mark_not hy,zero_mul]
        exact mul_nonneg (by positivity) (density_nn hp _ _)
    have he := (mul_le_mul_of_nonneg_right hj (hp.pos (update Y i u)).le)
    rw [expect_mul] at he
    have ht := he.trans (expect_le_expect (fun y _ => h₀ y))
    rw [← mul_expect] at ht
    rw [density,mark_of h,one_mul]
    unfold tiny at ht
    rw [one_div,inv_mul_le_iff₀ (by positivity), ← mul_assoc,← pow_add] at ht
    exact ht
  rw [density,mark_not h,zero_mul]
  exact mul_nonneg (by positivity) (expect_nonneg fun _ _ => density_nn hp _ _)

end

section
variable {r n κ : ℕ}

theorem small_set_cost (s : Scale r n κ) (L : Finset (Fin n))
    (hl : (L.card:ℝ) ≤ (κ:ℝ)^258) :
    (𝔼 y : Fin n, mark (y ∈ L)) * (κ:ℝ)^5 ≤ tiny κ 3000 := by
  rw [Fintype.expect_eq_sum_div_card, mark_sum,Fintype.card_coe,Fintype.card_fin]
  have hk := s.k0
  calc
    _ = ((L.card:ℝ) * (κ:ℝ)^5) * (1 / (n:ℝ)) := by ring
    _ ≤ ((κ:ℝ)^258 * (κ:ℝ)^5) * tiny κ 4096 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity))
        (one_div_le_one_div_of_le (by positivity) s.nlo) (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact s.spend le_rfl (by decide)

theorem small_fiber [NeZero n] {ω : Bits r n} (good : Neighbor ω κ)
    (s : Scale r n κ) {P : Side r n → ℝ} (hp : Smooth P κ)
    (Y : Side r n) (i : Fin r) (L : Finset (Fin n))
    (hl : (L.card:ℝ) ≤ (κ:ℝ)^258) :
    (𝔼 y, mark (y ∈ L) * density ω P (update Y i y)) ≤
      tiny κ 3000 * 𝔼 y, density ω P (update Y i y) := by
  apply le_trans (expect_le_expect fun y _ => mul_le_mul_of_nonneg_left
    (density_cap good s hp Y i y) (mark_nonneg (y ∈ L)))
  rw [← expect_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (small_set_cost s L hl)
    (expect_nonneg fun _ _ => density_nn hp _ _)

end


end Ramsey.Signed
