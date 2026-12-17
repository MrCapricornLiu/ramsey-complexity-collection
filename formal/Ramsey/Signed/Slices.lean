module
public import Ramsey.Signed.MatchGoal
public import Ramsey.Signed.Result

/-! # Embedding matching matrices into the original graph model -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [Nonempty V]

omit [Fintype I] [Fintype J] [Fintype V] [Nonempty V] in
theorem fill_twice {p : I → J} (hp : Injective p) (X : J → V) (x : I → V) :
    extend p (X ∘ p) (extend p x X) = X := by
  ext j
  by_cases h : ∃ i, p i = j
  · obtain ⟨i,rfl⟩ := h
    rw [hp.extend_apply]; rfl
  · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h]

omit [Fintype I] [Fintype J] [Fintype V] [Nonempty V] in
theorem fill_restrict {p : I → J} (hp : Injective p) (X : J → V) (x : I → V) :
    extend p x X ∘ p = x := funext (hp.extend_apply _ _)

variable [DecidableEq I] [DecidableEq J]

theorem avg_inserted {p : I → J} (hp : Injective p) (f : (J → V) → ℝ) :
    (𝔼 X, f X) = 𝔼 X, 𝔼 x, f (extend p x X) := by
  let e : (J → V) × (I → V) → (J → V) × (I → V) :=
    fun z => (extend p z.2 z.1,z.1 ∘ p)
  have he : Involutive e := by
    rintro ⟨X,x⟩
    exact Prod.ext (fill_twice hp X x) (fill_restrict hp X x)
  have ha := Fintype.expect_equiv he.toPerm (fun z => f (extend p z.2 z.1))
    (fun z => f z.1) (fun _ => rfl)
  simp only [← univ_product_univ,expect_product,Fintype.expect_const] at ha
  exact ha.symm

theorem avg_read {p : I → J} (hp : Injective p) (f : (I → V) → ℝ) :
    (𝔼 X : J → V, f (X ∘ p)) = 𝔼 x, f x := by
  rw [avg_inserted hp]
  simp only [fill_restrict hp,Fintype.expect_const]

end

section
variable {r n t κ : ℕ}

def sliceKey (p q : Fin t → Fin r) (z : (Fin t × Fin n) × Fin n) : BitKey r n :=
  crossKey (p z.1.1) (q z.1.1) z.1.2 z.2

theorem slice_inj {p : Fin t → Fin r} (hp : Injective p) (q : Fin t → Fin r) :
    Injective (sliceKey (n:=n) p q) := by
  rintro ⟨⟨i,x⟩,y⟩ ⟨⟨j,u⟩,v⟩ he
  rw [sliceKey,sliceKey,crossKey_eq] at he
  exact Prod.ext (Prod.ext (hp he.1.1) he.1.2) he.2.2

def slice (ω : Bits r n) (p q : Fin t → Fin r) : MatchBits t n :=
  fun j x y => ω (crossKey (p j) (q j) x y)

theorem avg_slice {p : Fin t → Fin r} (hp : Injective p) (q : Fin t → Fin r)
    (f : MatchBits t n → ℝ) :
    (𝔼 ω, f (slice ω p q)) = 𝔼 R, f R := by
  let e : ((Fin t × Fin n) × Fin n → Bool) ≃ MatchBits t n :=
    (Equiv.curry (Fin t × Fin n) (Fin n) Bool).trans
      (Equiv.curry (Fin t) (Fin n) (Fin n → Bool))
  apply Eq.trans (avg_read (slice_inj hp q) (fun z => f (e z)))
  exact Fintype.expect_equiv e _ f (fun _ => rfl)

def Simultaneous (ω : Bits r n) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ r → ∀ p q : Fin t → Fin r, Injective p → Injective q →
    Matched (slice ω p q)

def MatchRate (n : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → 2^(4096*t) ≤ n →
    (𝔼 R : MatchBits t n, mark (¬ Matched R)) ≤ 1 / (n:ℝ)^(4*t)

theorem step_eq (n : ℕ) : stepSize n = tiny (unitScale n) 32 := by
  rw [stepSize,tiny,unitScale,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm]

end

section
variable {r n t κ : ℕ}

theorem pow_from_row {a : ℕ} (h : 2^t ≤ κ) (hκ : κ^a ≤ n) :
    2^(a*t) ≤ n := by
  rw [Nat.mul_comm,pow_mul]
  exact (Nat.pow_le_pow_left h a).trans hκ

theorem Scale.within (s : Scale r n κ) (ht : t ≤ r) : 2^(4096*t) ≤ n :=
  pow_from_row ((Nat.pow_le_pow_right (by decide) ht).trans s.rk) s.lo

def AllSlices (ω : Bits r n) (t : ℕ) : Prop :=
  ∀ p q : Fin t → Fin r, Injective p → Injective q → Matched (slice ω p q)

theorem slices_prob (s : Scale r n κ) (rate : MatchRate n) (ht : 1 ≤ t) (htr : t ≤ r) :
    (𝔼 ω : Bits r n, mark (¬ AllSlices ω t)) ≤ tiny κ 4096 := by
  let I := (Fin t → Fin r) × (Fin t → Fin r)
  let Q (z : I) (ω : Bits r n) :=
    Injective z.1 ∧ Injective z.2 ∧ ¬ Matched (slice ω z.1 z.2)
  have he (ω : Bits r n) (h : ¬ AllSlices ω t) : ∃ z, Q z ω := by
    unfold AllSlices at h
    push Not at h
    obtain ⟨p,q,hp,hq,hn⟩ := h
    exact ⟨(p,q),hp,hq,hn⟩
  have hf (z : I) : (𝔼 ω, mark (Q z ω)) ≤ 1/(n:ℝ)^(4*t) := by
    by_cases hp : Injective z.1
    · apply le_trans (expect_le_expect (s:=univ) fun ω _ =>
        mark_mono (fun h : Q z ω => h.2.2))
      rw [avg_slice hp z.2 (fun R => mark (¬Matched R))]
      exact rate t ht (s.within htr)
    · simp only [Q,hp,false_and,mark_not (not_false),Fintype.expect_const]
      positivity
  apply le_trans (mark_union _ Q he hf)
  simp only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have hr : (r:ℝ) ≤ n := by exact_mod_cast s.r_le.trans s.k_n
  have hn : 1 ≤ (n:ℝ) := s.k1.trans (by exact_mod_cast s.k_n)
  have hn' := s.n0
  calc
    _ ≤ ((n:ℝ)^t * n^t) * (1/(n:ℝ)^(4*t)) :=
      mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity)
        (pow_le_pow_left₀ (by positivity) hr _)) (by positivity)
    _ = 1/(n:ℝ)^(2*t) := by rw [pow_mul,pow_mul]; field_simp; ring
    _ ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn' (le_self_pow₀ hn (by omega))
    _ ≤ _ := one_div_le_one_div_of_le (pow_pos s.k0 _) s.nlo

end

section
variable {r n κ : ℕ}

theorem simultaneous_prob (s : Scale r n κ) (rate : MatchRate n) :
    (𝔼 ω : Bits r n, mark (¬ Simultaneous ω)) ≤ tiny κ 16 := by
  let Q (i : Fin r) (ω : Bits r n) := ¬ AllSlices ω (i.val+1)
  have h (ω : Bits r n) (hn : ¬ Simultaneous ω) : ∃ i, Q i ω := by
    unfold Simultaneous at hn
    push Not at hn
    obtain ⟨t,ht,htr,p,q,hp,hq,hn⟩ := hn
    use ⟨t-1,by omega⟩
    unfold Q
    simp only [Nat.sub_add_cancel ht]
    exact fun he => hn (he p q hp hq)
  apply le_trans (mark_union _ Q h (fun i => slices_prob s rate (Nat.succ_pos i.val) i.isLt))
  rw [Fintype.card_fin]
  exact s.coeff s.rr (by decide)

structure GoodExact (ω : Bits r n) (κ : ℕ) : Prop where
  nbr : Neighbor ω κ
  sim : Simultaneous ω
  unit : κ = unitScale n

theorem good_exact_prob [NeZero n] (s : Scale r n (unitScale n)) (rate : MatchRate n) :
    (𝔼 ω : Bits r n, mark (¬ GoodExact ω (unitScale n))) ≤ tiny (unitScale n) 1 := by
  have h (ω : Bits r n) : mark (¬ GoodExact ω (unitScale n)) ≤
      mark (¬ Neighbor ω (unitScale n)) + mark (¬ Simultaneous ω) :=
    mark_union_two fun ha hb => ⟨ha,hb,rfl⟩
  apply le_trans (expect_le_expect fun ω _ => h ω)
  rw [expect_add_distrib]
  apply le_trans (add_le_add (neighbor_prob s) (simultaneous_prob s rate))
  rw [← two_mul]
  exact s.coeff s.k2 (by decide)

end


end Ramsey.Signed
