module
public import Ramsey.Unary.Ordered
public import Ramsey.Unary.RobustOrderPool

/-! # From packing in the original graph to ordered proofs after edits -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary

variable {V : Type} [Fintype V] {n k a q w : ℕ} {ε p r s : ℝ}

private theorem room_double (h : Room n k a q p r s) : Room n k (2*a) q p r s := by
  refine ⟨h.n_pos, h.k_le, h.q_ge, h.p_pos, h.p_le, h.r_pos, h.r_le,
    h.s_pos, h.price, h.room.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h.p_pos.le _)
  apply mul_le_mul_of_nonneg_left _ h.r_pos.le
  exact_mod_cast (show a ≤ 2*a by omega)

private theorem quota_double (a w : ℕ) (hp : 0 ≤ p) :
    2*quota a w p ≤ quota (2*a) w p := by
  unfold quota
  apply Nat.le_floor
  push_cast
  linarith [Nat.floor_le (show 0 ≤ (a:ℝ)*p^w/8 by positivity)]

/-- The order and the edited graph can both be chosen after the packing event.
Only the original graph is required to have no k-clique. -/
theorem robust_order_of_packed {R : V → V → Prop}
    (hn : 24*k*a ≤ Fintype.card V) (h : Room (Fintype.card V) k a q p r s)
    (hedit : (2*q-2)*orderLossCap (Fintype.card V) ε ≤ quota a (2*q-2) p)
    (hc : ¬ hasClique R k)
    (hp : Packed R (2*a) (tries (Fintype.card V) (2*q-2) p) (2*q-2) (quota (2*a) (2*q-2) p)) :
    RobustOrder ε k q s R := by
  refine ⟨hc, ?_⟩
  intro H hH o
  obtain ⟨M, hM, hdeg⟩ := hH.order_exceptional h.n_pos
  have hsize : (2*k)*(3*(2*a)) ≤ Fintype.card V - M.card := by
    have : 2*((2*k)*(3*(2*a))) ≤ Fintype.card V := by convert hn using 1; ring
    omega
  obtain ⟨B, hs, hd, ho, ha⟩ := ordered_pools_avoiding M hsize
  have h2 := room_double h
  obtain ⟨ht, hw⟩ := h2.attempts rfl
  obtain ⟨Z, f, hm⟩ := prune ht h2.a_pos hw hp B hs hd
  let A : Fin k → V → Prop := fun i v => v ∈ B (f i) ∧ v ∉ Z
  have hbudget : quota a (2*q-2) p + (2*q-2)*orderLossCap (Fintype.card V) ε ≤
      quota (2*a) (2*q-2) p := by
    have := quota_double a (2*q-2) h.p_pos.le
    omega
  have hm' : Many (fill H (Z ∪ M)) A (2*q-2) (quota a (2*q-2) p) :=
    hm.fill_after_loss hdeg hbudget
  have sep : ∀ i j, i < j → ∀ u v, A i u → A j v → u < v :=
    fun i j hij u v hu hv => ho _ _ (f.strictMono hij) u v hu.1 hv.1
  have avoid : ∀ i v, A i v → v ∉ Z ∪ M := by
    intro i v hv hbad
    exact (mem_union.mp hbad).elim hv.2 (ha (f i) v hv.1)
  have hsym : ∀ x y, fill H (Z ∪ M) x y → fill H (Z ∪ M) y x := by
    rintro x y ⟨hne,hx|hy|hr⟩
    · exact ⟨hne.symm,.inr (.inl hx)⟩
    · exact ⟨hne.symm,.inl hy⟩
    · exact ⟨hne.symm,.inr (.inr (hH.1 _ _ hr))⟩
  have h' : Room (Fintype.card V) (Fintype.card (Fin k)) a q p r s := by simpa using h
  have low := h'.hard hsym (fun _ hh => hh.1 rfl) hm'
  refine line_bound_of_charged H h.s_pos ?_
  intro F _ m π
  exact low F _ ((π.proves A h.q_ge (fun _ => sep)).fill_outside (Z ∪ M) avoid h.q_ge)

/-- One packing failure bound suffices for all admissible edits and all orders. -/
theorem robust_order_probability [LinearOrder V]
    (hn : 24*k*a ≤ Fintype.card V) (h : Room (Fintype.card V) k a q p r s)
    (hedit : (2*q-2)*orderLossCap (Fintype.card V) ε ≤ quota a (2*q-2) p) :
    probability (V := V) p (fun R => ¬ RobustOrder ε k q s R) ≤ risk (Fintype.card V) k p := by
  have hb := (packing_probability (V := V) h.p_pos.le h.p_le (2*a) _ _ _).trans
    ((room_double h).packing_error rfl)
  apply fail_bound h.p_pos.le h.p_le hb
  intro R _ _ hc hp
  exact robust_order_of_packed hn h hedit hc hp

end Ramsey.Unary
