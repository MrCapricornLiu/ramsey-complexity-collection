module
public import Ramsey.Signed.High
public import Ramsey.Signed.Model

/-! # Uniform signed common-neighborhood estimates -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
abbrev Port (r : ℕ) := Bool × Fin r
abbrev Pick (r n : ℕ) := Port r → Fin n

variable {r n : ℕ}

def node (p : Port r) (x : Fin n) : Vertex r n :=
  if p.1 then right p.2 x else left p.2 x

def bitAt (i j : Port r) (x y : Fin n) : BitKey r n :=
  (min (node i x) (node j y), max (node i x) (node j y))

theorem node_left (i : Fin r) (x : Fin n) : node (false,i) x = left i x := rfl
theorem node_right (i : Fin r) (x : Fin n) : node (true,i) x = right i x := rfl

@[simp] theorem node_eq {i j : Port r} {x y : Fin n} :
    node i x = node j y ↔ i = j ∧ x = y := by
  rcases i with ⟨b,i⟩; rcases j with ⟨c,j⟩
  cases b <;> cases c
  · simp [node_left]
  · simp [node_left,node_right,(cross_lt i j x y).ne]
  · simp [node_left,node_right,(cross_lt j i y x).ne']
  · simp [node_right]

theorem sorted_eq {α : Type} [LinearOrder α] {a b c d : α} :
    (min a b,max a b) = (min c d,max c d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [Prod.mk.injEq]
  rcases le_total a b with ha|ha <;> rcases le_total c d with hc|hc <;>
    simp only [min_eq_left ha, min_eq_right ha, max_eq_left ha, max_eq_right ha,
      min_eq_left hc,min_eq_right hc,max_eq_left hc,max_eq_right hc] <;> grind

theorem bitAt_eq {i j k : Port r} {x y u v : Fin n} (h : j ≠ i) :
    bitAt i j x y = bitAt i k u v ↔ j = k ∧ x = u ∧ y = v := by
  simp only [bitAt,sorted_eq,node_eq]
  grind

theorem bitAt_symm (i j : Port r) (x y : Fin n) :
    bitAt i j x y = bitAt j i y x := by
  rw [bitAt,bitAt,min_comm,max_comm]

theorem port_edge (ω : Bits r n) {i j : Port r} (h : i ≠ j) (x y : Fin n) :
    (graph ω).Adj (node i x) (node j y) ↔ ω (bitAt i j x y) = true := by
  change (node i x ≠ node j y ∧ _) ↔ _
  exact and_iff_right (fun he => h (node_eq.mp he).1)

def nbrWord (ω : Bits r n) (i : Port r) (S : Finset (Port r))
    (U : Pick r n) (x : Fin n) : ℝ :=
  ∏ j ∈ S, spin (ω (bitAt i j x (U j)))

theorem nbr_toggle (i : Port r) (S : Finset (Port r)) (hi : i ∉ S) (hs : S.Nonempty)
    (U : Pick r n) : Toggles (fun ω x => nbrWord ω i S U x) := by
  obtain ⟨j,hj⟩ := hs
  have hne (k) (hk : k ∈ S) : k ≠ i := fun eq => hi (eq ▸ hk)
  refine ⟨fun _ _ => by simp [nbrWord,abs_prod], fun x =>
    ⟨bitFlip (bitAt i j x (U j)),?_,?_⟩⟩
  · intro ω
    exact spin_once _ (fun k => bitAt i k x (U k)) _ _ hj rfl
      (fun k hk h => by simp [bitAt_eq (hne _ hk),h])
  · intro ω y hy
    exact spin_away _ (fun k => bitAt i k y (U k)) _ _
      (fun k hk => by simp [bitAt_eq (hne _ hk),hy])

def Neighbor (ω : Bits r n) (κ : ℕ) : Prop :=
  ∀ (i : Port r) (S : Finset (Port r)), i ∉ S → S.Nonempty →
    ∀ U, |𝔼 x, nbrWord ω i S U x| ≤ tiny κ 512

end

section
abbrev NbrIndex (r n : ℕ) := Port r × Finset (Port r) × Pick r n

variable {r n κ : ℕ}

theorem nbr_size (s : Scale r n κ) :
    (Fintype.card (NbrIndex r n) : ℝ) ≤ (κ:ℝ)^(40000*r) := by
  simp only [NbrIndex,Port,Pick,Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he : (2:ℝ)^(2*r) ≤ (κ:ℝ)^2 := by rw [Nat.mul_comm, pow_mul]; gcongr; exact s.twor
  calc
    _ ≤ ((κ:ℝ) * κ) * ((κ:ℝ)^2 * ((κ:ℝ)^8192)^(2*r)) := by
      exact mul_le_mul (mul_le_mul s.k2 s.rr (by positivity) s.k0.le)
        (mul_le_mul he (pow_le_pow_left₀ (by positivity) s.nhi _) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = (κ:ℝ)^(16384*r+4) := by rw [← pow_mul]; ring
    _ ≤ _ := pow_le_pow_right₀ s.k1 (by have := s.rows; omega)

theorem neighbor_prob [NeZero n] (s : Scale r n κ) :
    (𝔼 ω : Bits r n, mark (¬ Neighbor ω κ)) ≤ tiny κ 16 := by
  let f (c : NbrIndex r n) (ω : Bits r n) (x : Fin n) := nbrWord ω c.1 c.2.1 c.2.2 x
  let H (c : NbrIndex r n) := c.1 ∉ c.2.1 ∧ c.2.1.Nonempty
  have ht (c : NbrIndex r n) (hc : H c) : Toggles (f c) := nbr_toggle _ _ hc.1 hc.2 _
  refine le_trans ?_ (union_toggles s f H ht (nbr_size s))
  refine expect_le_expect fun ω _ => mark_mono fun hn hp => hn ?_
  intro i S hi hs U
  exact hp (i,S,U) ⟨hi,hs⟩

theorem abs_avg_le {I : Type} [Fintype I] (f : I → ℝ) :
    |𝔼 i, f i| ≤ 𝔼 i, |f i| := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,abs_div,
    abs_of_nonneg (show 0 ≤ (Fintype.card I : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem sum_off {I : Type} [DecidableEq I] (T : Finset I) (a : I)
    (ha : a ∈ T) (f : I → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ T, i ≠ a → |f i| ≤ b) :
    |(∑ i ∈ T, f i) - f a| ≤ T.card*b := by
  rw [← sum_erase_eq_sub ha]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ b (fun i hi => h _ (mem_erase.mp hi).2 (mem_erase.mp hi).1)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) hb

end

section
variable {r n κ : ℕ}

theorem prod_mark {I : Type} (S : Finset I) (f : I → Prop) :
    (∏ i ∈ S, mark (f i)) = mark (∀ i ∈ S, f i) := by
  by_cases h : ∀ i ∈ S, f i
  · rw [mark_of h]; exact prod_eq_one fun _ hi => mark_of (h _ hi)
  rw [mark_not h]
  push Not at h
  obtain ⟨i,hi,hf⟩ := h
  exact prod_eq_zero hi (mark_not hf)

def Links (ω : Bits r n) (i : Port r) (S : Finset (Port r))
    (U : Pick r n) (b : Port r → Bool) (x : Fin n) : Prop :=
  ∀ j ∈ S, ω (bitAt i j x (U j)) = b j

theorem spin_equal (x y : Bool) :
    2*mark (x = y) = 1 + spin y * spin x := by
  cases x <;> cases y <;> norm_num [spin,mark]

theorem scale_ports (s : Scale r n κ) (S : Finset (Port r)) :
    (2:ℝ)^S.card ≤ (κ:ℝ)^2 := by
  have hc : S.card ≤ 2*r := by simpa [Port] using card_le_univ S
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc).trans ?_
  rw [Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) s.twor _

theorem Neighbor.estimate [NeZero n] {ω : Bits r n} (good : Neighbor ω κ)
    (s : Scale r n κ) (i : Port r) (S : Finset (Port r)) (hi : i ∉ S)
    (U : Pick r n) (b : Port r → Bool) :
    |(2:ℝ)^S.card * (𝔼 x, mark (Links ω i S U b x)) - 1| ≤ tiny κ 256 := by
  let f (D : Finset (Port r)) := (∏ j ∈ D, spin (b j)) * (𝔼 x, nbrWord ω i D U x)
  have h₀ : f ∅ = 1 := by simp [f,nbrWord]
  have he : (2:ℝ)^S.card * (𝔼 x, mark (Links ω i S U b x)) = ∑ D ∈ S.powerset, f D := by
    have hprod (x : Fin n) : (2:ℝ)^S.card * mark (Links ω i S U b x) =
        ∑ D ∈ S.powerset, (∏ j ∈ D, spin (b j)) * nbrWord ω i D U x := by
      unfold Links
      rw [← prod_mark, ← prod_const, ← prod_mul_distrib]
      simp_rw [spin_equal,prod_one_add,prod_mul_distrib]
      rfl
    rw [mul_expect]
    simp_rw [hprod]
    rw [expect_sum_comm]
    exact sum_congr rfl fun _ _ => (mul_expect _ _ _).symm
  rw [he,← h₀]
  refine (sum_off _ ∅ (by simp) f (s.tiny_pos 512).le ?_).trans ?_
  · intro D hd hn
    have hsub := mem_powerset.mp hd
    have hl := good i D (fun h => hi (hsub h)) (nonempty_iff_ne_empty.mpr hn) U
    simpa [f,abs_mul,abs_prod] using hl
  · rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact s.spend (scale_ports s S) (by decide)

theorem Neighbor.enough [NeZero n] {ω : Bits r n} (good : Neighbor ω κ)
    (s : Scale r n κ) (i : Port r) (S : Finset (Port r)) (hi : i ∉ S)
    (U : Pick r n) (b : Port r → Bool) :
    tiny κ 3 ≤ 𝔼 x, mark (Links ω i S U b x) := by
  have he := (abs_le.mp (good.estimate s i S hi U b)).1
  have hh : tiny κ 256 ≤ 1/2 := by
    refine (s.tiny_mono (by decide : 1 ≤ 256)).trans ?_
    simpa [tiny] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) s.k2
  have h₁ : (2:ℝ)^S.card * tiny κ 3 ≤ 1/2 := by
    have h₂ : tiny κ 1 ≤ 1/2 := by
      simpa [tiny] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) s.k2
    exact (s.spend (scale_ports s S) (by decide : 2+1 ≤ 3)).trans h₂
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^S.card)
  linarith

theorem Neighbor.exists_link [NeZero n] {ω : Bits r n} (good : Neighbor ω κ)
    (s : Scale r n κ) (i : Port r) (S : Finset (Port r)) (hi : i ∉ S)
    (U : Pick r n) (b : Port r → Bool) :
    ∃ x, Links ω i S U b x := by
  by_contra! hn
  have hh := good.enough s i S hi U b
  simp only [fun x => mark_not (hn x),Fintype.expect_const] at hh
  exact (s.tiny_pos _).not_ge hh

end


end Ramsey.Signed
