module
public import Ramsey.Guards.Count

/-! # Independent sets in the ordered-pair graph -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

section
variable {h q : ℕ} {I : Type} [LinearOrder I]

def ordered (x : I → Cell h q) : SimpleGraph I where
  Adj i j := (i < j ∧ dotProduct (x i).u (x j).w = 0) ∨
             (j < i ∧ dotProduct (x j).u (x i).w = 0)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i => by simp⟩

theorem ordered_adj (x : I → Cell h q) {i j : I} (hij : i < j) :
    (ordered x).Adj i j ↔ dotProduct (x i).u (x j).w = 0 := by
  change (i < j ∧ _) ∨ (j < i ∧ _) ↔ _
  simp [hij, not_lt_of_ge hij.le]

theorem ordered_basis (x : I → Cell h q) (S : Finset I)
    (hs : (ordered x).IsClique ↑S) :
    LinearIndependent K (fun i : S => (x i).u) := by
  refine triangular _ (fun i => (x i).w) (fun i => (x i).diag) ?_
  intro i j hij
  have ht : i.val < j.val := hij
  exact (ordered_adj x ht).mp (hs i.property j.property ht.ne)

end

section
variable {h q : ℕ} {I : Type} [LinearOrder I]

def past (x : I → Cell h q) (i : I) : Plane h :=
  span K ((fun j => (x j).u) '' Set.Iio i)

def Stall (x : I → Cell h q) (i : I) (p : Cell h q) : Prop :=
  p.u ∈ past x i ∧ ∀ j, j < i → dotProduct (x j).u p.w = 1

def Silent (x : I → Cell h q) : Prop :=
  ∀ i j, i < j → dotProduct (x i).u (x j).w = 1

theorem stall_update (x : I → Cell h q) {i j : I} (hij : i ≤ j) (p r : Cell h q) :
    Stall (update x j p) i r ↔ Stall x i r := by
  have h₀ : past (update x j p) i = past x i := by
    unfold past
    exact congrArg (span K) (Set.image_congr fun k hk =>
      congrArg Cell.u (update_of_ne ((show k < i from hk).trans_le hij).ne _ _))
  unfold Stall
  rw [h₀]
  apply and_congr_right
  intro _
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [update_of_ne (hk.trans_le hij).ne]

theorem stall_avg (hh : 0 < h) (x : I → Cell h q) (i : I) :
    (𝔼 p, mark (Stall x i p)) ≤ 4/(2:ℝ)^h := by
  have := cells_nonempty h q hh
  by_cases hs : ∃ p, Stall x i p
  · obtain ⟨r,hr⟩ := hs
    refine le_trans ?_ (thin_avg (q := q) hh (past x i) r.w)
    refine expect_le_expect fun p _ => mark_mono fun hp => ⟨hp.1, mem_perp.mpr ?_⟩
    intro v hv
    refine Submodule.span_induction
      (p := fun y _ => dotProduct y (p.w - r.w) = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j,hj,rfl⟩
      rw [dotProduct_sub, hp.2 _ hj, hr.2 _ hj, sub_self]
    · simp
    · intro y z _ _ hy hz
      rw [add_dotProduct, hy, hz, add_zero]
    · intro a y _ hy
      rw [smul_dotProduct, hy, smul_zero]
  · push Not at hs
    simp [hs]
    positivity

theorem rank_stalls [Fintype I] (x : I → Cell h q) (hs : Silent x) :
    Fintype.card I ≤ (univ.filter fun i => Stall x i (x i)).card + h := by
  let S := univ.filter fun i => ¬ Stall x i (x i)
  have hl : LinearIndependent K (fun i : S => (x i).u) := by
    apply independent_of_past
    intro i hi
    apply (mem_filter.mp i.property).2
    refine ⟨span_mono ?_ hi, fun j hj => hs j i hj⟩
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj,rfl⟩
  have he : S.card ≤ h := by simpa [K,Addr] using hl.fintype_card_le_finrank
  calc
    _ = _ + S.card := by rw [← card_univ]; exact (card_filter_add_card_filter_not _).symm
    _ ≤ _ := Nat.add_le_add_left he _

end

section
variable {h q : ℕ} {I : Type} [LinearOrder I] [Fintype I]

theorem stalls_bound (hh : 0 < h) (S : Finset I) :
    (𝔼 x : I → Cell h q, mark (∀ i ∈ S, Stall x i (x i))) ≤ (4/(2:ℝ)^h)^S.card := by
  have := cells_nonempty h q hh
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hlt ih =>
    have hi : i ∉ S := fun hi => (hlt i hi).false
    let f (x : I → Cell h q) := mark (∀ j ∈ S, Stall x j (x j))
    have he (x : I → Cell h q) (p : Cell h q) :
        mark (∀ j ∈ insert i S, Stall (update x i p) j ((update x i p) j)) =
          f x * mark (Stall x i p) := by
      unfold f
      rw [← mark_and, forall_mem_insert, and_comm, update_self, stall_update x le_rfl]
      apply congrArg mark
      apply propext
      refine and_congr_left' ?_
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [update_of_ne (hlt j hj).ne, stall_update x (hlt j hj).le]
    rw [card_insert_of_notMem hi, pow_succ, avg_update i]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [expect_mul]
    refine expect_le_expect fun x _ => ?_
    simp_rw [he]
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (stall_avg hh x i) (mark_nonneg _)

theorem silent_bound (hh : 0 < h) :
    (𝔼 x : Fin (5*h) → Cell h q, mark (Silent x)) ≤
      (2:ℝ)^(5*h) * (4/2^h)^(4*h) := by
  let P (S : Finset (Fin (5*h))) (x : Fin (5*h) → Cell h q) :=
    S.card = 4*h ∧ ∀ i ∈ S, Stall x i (x i)
  have hu (x : Fin (5*h) → Cell h q) (hx : Silent x) : ∃ S, P S x := by
    have hs := rank_stalls x hx
    rw [Fintype.card_fin] at hs
    obtain ⟨S,hsub,hcard⟩ := exists_subset_card_eq
      (s := univ.filter fun i => Stall x i (x i)) (show 4*h ≤ _ by omega)
    exact ⟨S,hcard,fun i hi => (mem_filter.mp (hsub hi)).2⟩
  have hp (S : Finset (Fin (5*h))) :
      (𝔼 x, mark (P S x)) ≤ (4/(2:ℝ)^h)^(4*h) := by
    by_cases hs : S.card = 4*h
    · simpa [P,hs] using stalls_bound (q := q) hh S
    · have := cells_nonempty h q hh
      simp [P,hs]
      positivity
  simpa [Fintype.card_finset] using mark_union Silent P hu hp

end

section
theorem avg_embedded {I V Z : Type}
    [Fintype I] [Fintype V] [Fintype Z] [DecidableEq I] [DecidableEq Z] [Nonempty V]
    (e : I ↪ Z) (f : (I → V) → ℝ) :
    (𝔼 x : Z → V, f (x ∘ e)) = 𝔼 b, f b := by
  convert avg_restrict e f using 2
  ext
  simp

end

section
variable {h q : ℕ}

theorem indep_numbers (hh : 64 ≤ h) :
    ((2:ℝ)^(3*h/4))^(5*h) * (2^(5*h) * (4/2^h)^(4*h)) ≤ 1/4 := by
  have hx : (3*h/4)*(5*h) + (5*h + 2*(4*h)) + 2 ≤ h*(4*h) := by
    have ha := Nat.mul_le_mul_right h (Nat.div_mul_le_self (3*h) 4)
    nlinarith [Nat.mul_le_mul_right h hh]
  rw [show (4 : ℝ) = 2^2 by norm_num, div_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    ← mul_div_assoc, ← mul_div_assoc, ← pow_add, ← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hx

theorem independent_bound (hh : 64 ≤ h) :
    (𝔼 x : Space h → Cell h q, mark (∃ S : Finset (Space h),
      (ordered x).IsIndepSet ↑S ∧ 5*h ≤ S.card)) ≤ 1/4 := by
  have hp : 0 < h := by omega
  have := cells_nonempty h q hp
  let Q (x : Space h → Cell h q) :=
    ∃ S : Finset (Space h), (ordered x).IsIndepSet ↑S ∧ 5*h ≤ S.card
  let E := Fin (5*h) ↪ Space h
  let P (e : E) (x : Space h → Cell h q) := Silent (x ∘ e)
  have hu (x : Space h → Cell h q) (hx : Q x) : ∃ e, P e x := by
    obtain ⟨S,hs,hl⟩ := hx
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hl
    let e := T.orderEmbOfFin hc
    refine ⟨e.toEmbedding, ?_⟩
    intro i j hij
    have he : e i < e j := e.strictMono hij
    have hi : e i ∈ S := ht (T.orderEmbOfFin_mem hc i)
    have hj : e j ∈ S := ht (T.orderEmbOfFin_mem hc j)
    exact bit_one fun h₀ => hs hi hj he.ne ((ordered_adj x he).mpr h₀)
  have hb (e : E) : (𝔼 x, mark (P e x)) ≤
      (2:ℝ)^(5*h) * (4/2^h)^(4*h) := by
    exact (avg_embedded e (fun y : Fin (5*h) → Cell h q => mark (Silent y))).le.trans
      (silent_bound hp)
  have hc : Fintype.card E ≤ (2^(3*h/4))^(5*h) := by
    have hc' := Fintype.card_le_of_injective (fun e : Fin (5*h) ↪ Space h =>
      (e : Fin (5*h) → Space h)) Embedding.coe_injective
    simpa [E,Space,Fintype.card_fun] using hc'
  refine (mark_union Q P hu hb).trans (le_trans ?_ (indep_numbers hh))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end


end Ramsey.Guards
