module
public import Ramsey.Guards.Count
public import Ramsey.Slice.Sampling

/-! # Two independent rows for every ordinary vertex -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open Module Submodule
open Ramsey.Guards
namespace Ramsey.Excess

abbrev Duo (h : ℕ) := Bool → Addr h

variable {h t : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def Spread (a : V → Duo h) (l : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ l → ∀ (e : Fin t ↪ V) (b : Fin t → V),
    (∀ i j, e i ≠ b j) →
    t < finrank K (span K (Set.range (fun i : Fin t × Bool =>
      (a (e i.1) - a (b i.1)) i.2)))

/-- A star forest of differences has a uniform image. The centres may repeat. -/
lemma diff_prob (e : Fin t ↪ V) (b : Fin t → V)
    (he : ∀ i j, e i ≠ b j) (f : Fin t → Duo h) (s : Finset (Fin t)) :
    (𝔼 a : V → Duo h, Guards.mark (∀ i ∈ s, a (e i) - a (b i) = f i)) =
      ((Fintype.card (Duo h) : ℝ)⁻¹)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, pow_succ, ← ih,
      avg_update (e i) (fun a : V → Duo h => Guards.mark (∀ j ∈ insert i s, a (e j) - a (b j) = f j))]
    rw [Finset.expect_mul]
    refine expect_congr rfl fun a _ => ?_
    have eq (y : Duo h) :
        (∀ j ∈ insert i s, update a (e i) y (e j) - update a (e i) y (b j) = f j) ↔
        (∀ j ∈ s, a (e j) - a (b j) = f j) ∧ y = f i + a (b i) := by
      rw [forall_mem_insert, and_comm, update_self, update_of_ne (he i i).symm,
        sub_eq_iff_eq_add]
      apply and_congr_left
      intro _
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have hij : j ≠ i := fun h => hi (h ▸ hj)
      rw [update_of_ne (e.injective.ne hij), update_of_ne (he i j).symm]
    simp_rw [eq, mark_and]
    rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card, Fintype.sum_eq_single (f i + a (b i))]
    · simp
    · intro x hx
      simp [hx]

abbrev Codes (V : Type) (h t : ℕ) :=
  (Fin t ↪ V) × (Fin t → V) × (Fin t → Addr h) × (Fin t × Bool → Fin t → K)

def Bad (t : ℕ) (a : V → Duo h) : Prop :=
  ∃ (e : Fin t ↪ V) (b : Fin t → V), (∀ i j, e i ≠ b j) ∧
    finrank K (span K (Set.range (fun i : Fin t × Bool =>
      (a (e i.1) - a (b i.1)) i.2))) ≤ t

lemma code_bound :
    (𝔼 a : V → Duo h, Guards.mark (Bad t a)) ≤
      (Fintype.card (Codes V h t) : ℝ) * (Fintype.card (Duo h) : ℝ)⁻¹^t := by
  let event (z : Codes V h t) (a : V → Duo h) :=
    (∀ i j, z.1 i ≠ z.2.1 j) ∧
    ∀ i ∈ (univ : Finset (Fin t)),
      a (z.1 i) - a (z.2.1 i) = (fun b => ∑ j, z.2.2.2 (i,b) j • z.2.2.1 j)
  apply mark_union _ event
  · rintro a ⟨e,b,hb,hl⟩
    obtain ⟨u,c,hc⟩ := Slice.pad_span (fun i : Fin t × Bool =>
      (a (e i.1) - a (b i.1)) i.2) hl
    exact ⟨(e,b,u,c), hb, fun i _ => funext fun j => hc (i,j)⟩
  rintro ⟨e,b,u,c⟩
  by_cases hb : ∀ i j, e i ≠ b j
  · refine le_trans (expect_le_expect (g := fun a : V → Duo h =>
        Guards.mark (∀ i ∈ (univ : Finset (Fin t)), a (e i) - a (b i) =
          (fun v => ∑ j, c (i,v) j • u j))) (fun _ _ => mark_mono And.right)) ?_
    simpa using (diff_prob e b hb (fun i v => ∑ j, c (i,v) j • u j) univ).le
  · simp [event,hb]; positivity

omit [DecidableEq V] in
lemma count_codes {a : ℕ} (hv : Fintype.card V ≤ 2^(5*a))
    (ht : 1 ≤ t) (ht' : t ≤ 20*a) (hh : 256*a ≤ h) :
    Fintype.card (Codes V h t) * 2^(100*a) ≤ (Fintype.card (Duo h))^t := by
  have he : Fintype.card (Fin t ↪ V) ≤ Fintype.card (Fin t → V) :=
    Fintype.card_le_of_injective _ Embedding.coe_injective
  unfold Codes
  simp only [Fintype.card_prod]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)) ?_
  simp only [Duo, Addr, Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool, K,ZMod.card]
  grw [hv]
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  nlinarith

lemma exists_rows {a : ℕ} (hv : Fintype.card V ≤ 2^(5*a)) (hh : 256*a ≤ h) :
    ∃ y : V → Duo h, Spread y (20*a) := by
  have hprob (i : Fin (20*a)) : (𝔼 y : V → Duo h, Guards.mark (Bad (i+1 : ℕ) y)) ≤
      ((2:ℝ)^(100*a))⁻¹ := by
    refine (code_bound (V:=V) (t:=i+1)).trans ?_
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
    rw [mul_comm]
    exact_mod_cast count_codes hv (t:=i+1) (by omega) (by omega) hh
  have hp := mark_union (fun y : V → Duo h => ¬Spread y (20*a))
    (fun i : Fin (20*a) => Bad (i+1 : ℕ)) (by
      intro y hy
      unfold Spread at hy
      push Not at hy
      obtain ⟨t,ht,ht',e,b,hb,he⟩ := hy
      exact ⟨⟨t-1,by omega⟩, by change Bad (t-1+1) _; rw [Nat.sub_add_cancel ht]; exact ⟨e,b,hb,he⟩⟩)
      hprob
  by_contra! hbad
  have hc : (20:ℝ)*a < 2^(100*a) := by
    exact_mod_cast lt_of_le_of_lt (show 20*a ≤ 100*a by omega) Nat.lt_two_pow_self
  simp only [hbad,Guards.mark,not_false_eq_true,ite_true,Fintype.expect_const,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
    ← div_eq_mul_inv] at hp
  exact ((div_lt_one (by positivity)).mpr hc).not_ge hp

end Ramsey.Excess
