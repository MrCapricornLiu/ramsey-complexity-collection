module
public import Ramsey.AdaptiveCode.ListsGoal
public import Ramsey.Adaptive

/-! # Sparse lists by independent cyclic shifts

Embed an a-element pool in each row and shift a fixed list of length ℓ
cyclically, independently across rows. No independence among positions
of the same row is needed. Overlap of different pools is allowed.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {ι Ω V C : Type} {a ℓ e t : ℕ}

section Window

variable [DecidableEq V]

private def window (p : Fin a ↪ V) (h : ℓ ≤ a) (u : Fin a) : Finset V :=
  univ.image fun j : Fin ℓ => p (Fin.castLE h j + u)

private theorem window_card (p : Fin a ↪ V) (h : ℓ ≤ a) (u : Fin a) :
    (window p h u).card = ℓ := by
  have inj : Injective (fun j : Fin ℓ => p (Fin.castLE h j + u)) :=
    fun _ _ he => Fin.castLE_injective h (add_right_cancel (p.injective he))
  rw [window, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private theorem window_mass (p : Fin a ↪ V) (h : ℓ ≤ a) (v : V) :
    (𝔼 u : Fin a, flag (v ∈ window p h u)) ≤ (ℓ : ℝ) / a := by
  let A := fun (j : Fin ℓ) (u : Fin a) => p (Fin.castLE h j + u) = v
  have single (j : Fin ℓ) : (𝔼 u, flag (A j u)) ≤ 1 / (a : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    by_cases found : ∃ x, A j x
    · obtain ⟨x, hx⟩ := found
      have unique : ∀ y, y ≠ x → flag (A j y) = 0 := by
        intro y hy
        exact ite_eq_right (fun h' => hy (add_left_cancel (p.injective (h'.trans hx.symm))))
      rw [Fintype.sum_eq_single x unique]
      exact (show flag (A j x) = 1 from ite_eq_left hx).le
    · rw [sum_eq_zero fun x _ => show flag (A j x) = 0 from
          ite_eq_right (fun h' => found ⟨x, h'⟩)]
      norm_num
  have cover : ∀ u, v ∈ window p h u → ∃ j, A j u := by
    intro u hu
    obtain ⟨j, _, hj⟩ := mem_image.mp hu
    exact ⟨j, hj⟩
  refine (flag_union_bound _ A cover single).trans ?_
  rw [Fintype.card_fin, mul_one_div]

private theorem row_sampler (pool : ι → Finset V) (hpool : ∀ i, a ≤ (pool i).card)
    (h : ℓ ≤ a) :
    ∃ S : ι → Fin a → Finset V,
      (∀ i u, S i u ⊆ pool i ∧ (S i u).card = ℓ) ∧
      ∀ i v, (𝔼 u, flag (v ∈ S i u)) ≤ (ℓ : ℝ) / a := by
  have emb (i : ι) : ∃ p : Fin a ↪ V, ∀ x, p x ∈ pool i := by
    obtain ⟨f⟩ := Embedding.nonempty_of_card_le
      (show Fintype.card (Fin a) ≤ Fintype.card ↥(pool i) by simpa using hpool i)
    exact ⟨⟨fun x => f x, fun _ _ hx => f.injective (Subtype.ext hx)⟩, fun x => (f x).2⟩
  choose p hp using emb
  refine ⟨fun i => window (p i) h, ?_, fun i => window_mass (p i) h⟩
  intro i u
  refine ⟨?_, window_card _ _ _⟩
  intro v hv
  obtain ⟨j, _, rfl⟩ := mem_image.mp hv
  exact hp _ _

end Window

section Independent

variable [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

/-- Independent row events can be prescribed on any subset of the rows. -/
private theorem rows_mass (A : ι → Ω → Prop) (S : Finset ι) :
    (𝔼 σ : ι → Ω, flag (∀ i ∈ S, A i (σ i))) = ∏ i ∈ S, 𝔼 u, flag (A i u) := by
  induction S using Finset.induction_on with
  | empty => simp [flag]
  | insert i S hi ih =>
    rw [prod_insert hi, ← ih, expect_resample i, Fintype.expect_mul_expect]
    refine expect_congr rfl fun u _ => expect_congr rfl fun σ _ => ?_
    have h : (∀ j ∈ S, A j (update σ i u j)) ↔ ∀ j ∈ S, A j (σ j) := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [forall_mem_insert, update_self, h]
    by_cases hu : A i u <;> simp [flag, hu]

private theorem pair_mass (P Q : Ω → Prop) {i j : ι} (hij : i ≠ j) :
    (𝔼 σ : ι → Ω, flag (P (σ i) ∧ Q (σ j))) =
      (𝔼 u, flag (P u)) * (𝔼 u, flag (Q u)) := by
  simpa [hij, hij.symm] using rows_mass (fun k => if k = i then P else Q) {i,j}

private theorem rows_tail (A : ι → Ω → Prop) [∀ i u, Decidable (A i u)] {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i, (𝔼 u, flag (A i u)) ≤ r) (t : ℕ) :
    (𝔼 σ : ι → Ω, flag (t ≤ #{i | A i (σ i)})) ≤ (2 : ℝ)^(Fintype.card ι) * r^t := by
  let B (S : Finset ι) (σ : ι → Ω) := S.card = t ∧ ∀ i ∈ S, A i (σ i)
  have cover : ∀ σ : ι → Ω, t ≤ #{i | A i (σ i)} → ∃ S, B S σ := by
    intro σ hs
    obtain ⟨S, hs', hc⟩ := exists_subset_card_eq hs
    exact ⟨S, hc, fun _ hi => (mem_filter.mp (hs' hi)).2⟩
  have bound (S : Finset ι) : (𝔼 σ, flag (B S σ)) ≤ r^t := by
    by_cases hc : S.card = t
    · simp only [B, hc, true_and, rows_mass]
      calc
        _ ≤ ∏ _i ∈ S, r := prod_le_prod₀
          (fun _ _ => expect_nonneg fun _ _ => by unfold flag; split <;> norm_num)
          (fun i _ => hA i)
        _ = _ := by rw [prod_const, hc]
    · simpa [B, hc, flag] using pow_nonneg hr t
  simpa only [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat] using
    flag_union_bound _ B cover bound

end Independent

private def Edited (E : Finset (V × V)) (S : ι → Finset V) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ u ∈ S i, ∃ v ∈ S j, (u,v) ∈ E

variable [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

/-- Union over ordered pairs of distinct rows, paying at most k² choices. -/
private theorem edit_bound (S : ι → Ω → Finset V)
    (hs : ∀ i v, (𝔼 u, flag (v ∈ S i u)) ≤ (ℓ : ℝ) / a) (E : Finset (V × V)) :
    (𝔼 σ : ι → Ω, flag (Edited E (fun i => S i (σ i)))) ≤
      (E.card : ℝ) * ((Fintype.card ι : ℝ) * ℓ / a)^2 := by
  let B (z : ↥E × ι × ι) (σ : ι → Ω) := z.2.1 ≠ z.2.2 ∧
    z.1.val.1 ∈ S z.2.1 (σ z.2.1) ∧ z.1.val.2 ∈ S z.2.2 (σ z.2.2)
  have cover : ∀ σ : ι → Ω, Edited E (fun i => S i (σ i)) → ∃ z, B z σ := by
    rintro σ ⟨i,j,hij,u,hu,v,hv,he⟩
    exact ⟨(⟨(u,v),he⟩,i,j),hij,hu,hv⟩
  have bound (z) : (𝔼 σ, flag (B z σ)) ≤ ((ℓ : ℝ) / a)^2 := by
    obtain ⟨p,i,j⟩ := z
    by_cases hij : i ≠ j
    · have hB (σ : ι → Ω) : B (p,i,j) σ ↔ p.val.1 ∈ S i (σ i) ∧ p.val.2 ∈ S j (σ j) :=
        ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩
      simp_rw [hB]
      rw [pair_mass (fun u => p.val.1 ∈ S i u) (fun u => p.val.2 ∈ S j u) hij, sq]
      exact mul_le_mul (hs _ _) (hs _ _)
        (expect_nonneg fun _ _ => by unfold flag; split <;> norm_num) (by positivity)
    · simpa [B, hij, flag] using sq_nonneg ((ℓ : ℝ) / a)
  refine (flag_union_bound _ B cover bound).trans ?_
  simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  exact le_of_eq (by ring)

variable [DecidableEq V] [Fintype C]

private def Excess (error : C → ι → Finset V) (t : ℕ) (S : ι → Finset V) : Prop :=
  ∃ c, t ≤ #{i | (S i ∩ error c i).Nonempty}

private theorem error_bound (S : ι → Ω → Finset V)
    (hs : ∀ i v, (𝔼 u, flag (v ∈ S i u)) ≤ (ℓ : ℝ) / a)
    (error : C → ι → Finset V) (he : ∀ c i, (error c i).card ≤ e) (t : ℕ) :
    (𝔼 σ : ι → Ω, flag (Excess error t (fun i => S i (σ i)))) ≤
      (Fintype.card C : ℝ) * 2^(Fintype.card ι) * ((ℓ : ℝ) * e / a)^t := by
  let A (c : C) (i : ι) (u : Ω) := (S i u ∩ error c i).Nonempty
  have hit (c : C) (i : ι) : (𝔼 u, flag (A c i u)) ≤ (ℓ : ℝ) * e / a := by
    let B (v : ↥(error c i)) (u : Ω) := v.val ∈ S i u
    have cover : ∀ u, A c i u → ∃ v, B v u := by
      rintro u ⟨v, hv⟩
      obtain ⟨hvs, hve⟩ := mem_inter.mp hv
      exact ⟨⟨v,hve⟩,hvs⟩
    refine (flag_union_bound _ B cover (fun v => hs i v.val)).trans ?_
    rw [Fintype.card_coe]
    calc
      _ ≤ (e : ℝ) * (ℓ / (a : ℝ)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (he c i))
        (by positivity)
      _ = _ := by ring
  rw [mul_assoc]
  exact flag_union_bound _ (fun c (σ : ι → Ω) => t ≤ #{i | A c i (σ i)})
    (fun _ h => h) (fun c => rows_tail (A c) (by positivity) (hit c) t)

theorem lists : ListsGoal := by
  intro ι V C _ _ _ _ E error pool a ℓ e t ha hℓ hp he hsmall
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨S, valid, hs⟩ := row_sampler pool hp hℓ
  let L (σ : ι → Fin a) := fun i => S i (σ i)
  have hit := edit_bound S hs E
  have miss := error_bound S hs error he t
  by_contra hn
  have h : (1 : ℝ) ≤ 𝔼 σ, (flag (Edited E (L σ)) + flag (Excess error t (L σ))) := by
    refine le_expect univ_nonempty fun σ _ => ?_
    by_cases hE : Edited E (L σ)
    · rw [show flag (Edited E (L σ)) = 1 from ite_eq_left hE]
      exact le_add_of_nonneg_right (by unfold flag; split <;> norm_num)
    have hx : Excess error t (L σ) := by
      by_contra hm
      apply hn
      refine ⟨L σ, fun i => valid i (σ i), ?_, ?_⟩
      · exact fun i j hij u hu v hv huv => hE ⟨i,j,hij,u,hu,v,hv,huv⟩
      · exact fun c => lt_of_not_ge (fun hc => hm ⟨c,hc⟩)
    rw [show flag (Edited E (L σ)) = 0 from ite_eq_right hE,
      show flag (Excess error t (L σ)) = 1 from ite_eq_left hx, zero_add]
  rw [expect_add_distrib] at h
  exact hsmall.not_ge (h.trans (add_le_add hit miss))

end Ramsey.AdaptiveCode
