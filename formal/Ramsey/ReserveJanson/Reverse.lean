module
public import Ramsey.ReserveJanson.Record
public import Ramsey.ReserveJanson.Book

/-! # From an adaptive obstruction to a fixed record -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

/-- Removing zero weights does not change either the normalisation or the
overlap sum. The test on the restricted family still quantifies over all
its candidates, including any that have been assigned zero weight. -/
theorem restrict_eligible {X B : Type} [Fintype X] [DecidableEq B]
    (A : X → Finset B) (p : X → Prop) [Fintype (Subtype p)] {δ : ℝ} {w : X → ℝ}
    (hw : Distribution w) (he : energy A w ≤ δ) (support : ∀ x, 0 < w x → p x) :
    Eligible (fun x : Subtype p => A x.val) δ := by
  have hs (f : X → ℝ) :
      (∑ x : Subtype p, w x.val * f x.val) = ∑ x, w x * f x := by
    rw [← sum_subtype (univ.filter p) (fun x => by simp) (fun x => w x * f x)]
    refine sum_filter_of_ne fun x _ hx => support x ?_
    exact lt_of_le_of_ne (hw.1 x) (left_ne_zero_of_mul hx).symm
  refine ⟨fun x => w x.val, ⟨fun x => hw.1 x.val, ?_⟩, ?_⟩
  · simpa only [mul_one, hw.2] using hs (fun _ => 1)
  refine le_trans (le_of_eq ?_) he
  unfold energy
  rw [← hs (fun x => ∑ y, w y * cost (A x ∩ A y).card)]
  refine sum_congr rfl fun x _ => ?_
  exact congrArg (w x.val * ·) (hs (fun y => cost (A x.val ∩ A y).card))

variable {V : Type} {k q L s : ℕ} {P A r T δ : ℝ}
    {e : Fin k → Fin q → V} {F : Finset (Index k)} {K : Fin k → Finset (Index k)}
    {active : Fin k → Fin q → Prop} {code : Fin k → Fin q → Token k L}
    {G : Finset (Token k L)} {w : Token k L → Tuple k q → ℝ}
    {R : Forbidden k V} {Q : Fin k → ℝ}

theorem PerSeed.caps (h : PerSeed F K G w Q s P A T) (hs : 2 ≤ s) (hP : 0 < P)
    (hr : 0 ≤ r) (hT : 0 ≤ T) (hA : 2 ^ s ≤ r * A) :
    Caps F id K G w Q s P r T :=
  ⟨hs,hP,hr,hT,h.combined,fun i =>
    hA.trans (mul_le_mul_of_nonneg_left (h.localSize i) hr),h.small,h.large⟩

theorem Placement.eligible_record [DecidableEq V] (h : Placement e F K active code)
    (c : Bool) (hz : Seeded F id K code G w) (ha : Avoids R e F active G w)
    (hc : Caps F id K G w Q s P r T) (hr : (k : ℝ) * r ≤ 1 / 2)
    (hb : budget k P r T ≤ δ) : Eligible (Register.bits (h.record R c)) δ := by
  obtain ⟨hd,he⟩ := eligible (Fin k) (Tuple k q) (Fin q) (Index k) (V × V) L F
    (slot e) id K code G w Q s P r T h.ordered (distinct_slot h.buckets F)
    hz hc (by simpa only [Fintype.card_fin] using hr)
  rw [Fintype.card_fin] at he
  refine restrict_eligible (reserved F (slot e) id) (Register.Candidate (h.record R c))
    hd (he.trans hb) ?_
  intro x hx
  by_contra hn
  apply hx.not_ge
  exact expect_le (good_nonempty hz.alphabet hz.many) fun z hzg =>
    le_of_not_gt fun hw => hn (h.candidate c hz ha hzg hw)

/-- Both the record space and its readouts are fixed before g is introduced. -/
theorem reverse : ReverseGoal := by
  intro m k q L s P A r T δ hb hq hk hL hs hP hr hT hA hk' hδ V _ _ hv
  refine ⟨Register V k q L, inferInstance, Register.Candidates,
    (fun _ => inferInstance), Register.bits, Register.reader, register_card hv hb hq hk hL, ?_⟩
  rintro g ⟨c,R,ho,hcov,e,F,K,active,code,G,w,Q,h,hz,ha,hp⟩
  exact ⟨h.record R c, h.eligible_record c hz ha (hp.caps hs hP hr hT hA) hk' hδ, h.miss ho hcov⟩

theorem graph_finite : GraphFiniteGoal := by
  intro m k q L s P A r T δ hb hq hk hL hs hP hr hT hA hk' hδ hδ' V _ _ hv
  obtain ⟨R,iR,X,iX,bits,reader,hcard,hcover⟩ :=
    reverse m k q L s P A r T δ hb hq hk hL hs hP hr hT hA hk' hδ V hv
  have hu := result R (BitsGraph V) (V × V) X bits reader δ hδ'
  exact (expect_le_expect (fun g _ => flag_le (hcover g))).trans
    (hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le))

end Ramsey.ReserveJanson
