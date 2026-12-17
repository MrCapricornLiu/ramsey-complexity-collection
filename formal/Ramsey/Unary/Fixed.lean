module
public import Ramsey.Unary.Arithmetic
public import Ramsey.Unary.Local

/-! # From finite probability bounds to simultaneous lower bounds -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary

variable {ι V : Type} [Fintype V] [LinearOrder V]
variable {k a q : ℕ} {p r s : ℝ}

/-- A union bound for implications on the support of the graph law. -/
lemma split_probability (hp : 0 ≤ p) (hp1 : p ≤ 1) {E G H : (V → V → Prop) → Prop}
    (h : ∀ R, (∀ x y, R x y → R y x) → (∀ v, ¬ R v v) → E R → G R ∨ H R) :
    probability p E ≤ probability p G + probability p H := by
  unfold probability
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun x _ => by
    split
    · exact hp
    · exact sub_nonneg.mpr hp1)
  let R := rand (fun b => b = true) g
  have h' := h R (by intro x y hxy; exact ⟨hxy.1.symm,
    by rw [min_comm,max_comm]; exact hxy.2⟩) (fun v hv => hv.1 rfl)
  change flag (E R) ≤ flag (G R) + flag (H R)
  unfold flag
  split_ifs <;> first | norm_num1; done | tauto

lemma fail_bound (hp : 0 ≤ p) (hp1 : p ≤ 1) {E B : (V → V → Prop) → Prop}
    (hb : probability p (fun R => ¬ B R) ≤ 1/((Fintype.card V:ℝ)+1))
    (h : ∀ R, (∀ x y, R x y → R y x) → (∀ v, ¬ R v v) →
      (¬ hasClique R k) → B R → E R) :
    probability p (fun R => ¬ E R) ≤ risk (Fintype.card V) k p := by
  refine le_trans (split_probability hp hp1 ?_) (add_le_add (clique_probability hp hp1 k) hb)
  intro R sym irr hn
  by_cases hc : hasClique R k
  · exact .inl hc
  exact .inr (fun hb' => hn (h R sym irr hc hb'))

lemma line_bound_of_charged {ordered : Bool} (R : V → V → Prop)
    (hs : 0 < s) (hl : ∀ (F : Type) [Field F] (n : ℕ) (π : Sequence (Fin k) F R ordered n),
      s ≤ (π.charged q).card) : LineBound R ordered k q s := by
  intro F _ n π
  have h := hl F n π
  have hc : 0 < (π.charged q).card := by exact_mod_cast (hs.trans_le h)
  exact ⟨h, h.trans (by exact_mod_cast π.card_charged_le_monomials q),
    h.trans (by exact_mod_cast π.card_charged_le_size q),
    π.degree_of_charged (card_pos.mp hc)⟩

omit [LinearOrder V] in
lemma Room.hard [Fintype ι] {R : V → V → Prop} {A : ι → V → Prop}
    (h : Room (Fintype.card V) (Fintype.card ι) a q p r s)
    (sym : ∀ x y, R x y → R y x) (irr : ∀ v, ¬ R v v)
    (hm : Many R A (2*q-2) (quota a (2*q-2) p)) : Hard R A q s := by
  have : Nonempty V := Fintype.card_pos_iff.mp h.n_pos
  exact hard_of_many sym irr h.q_ge hm h.r_pos h.r_le (h.mask rfl
    (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le))

lemma Room.fixed [Fintype ι] (h : Room (Fintype.card V) (Fintype.card ι) a q p r s)
    (A : ι → V → Prop) (hA : ∀ i, a ≤ (univ.filter (A i)).card) :
    probability p (fun R => ¬ Many R A (2*q-2) (quota a (2*q-2) p)) ≤
      1/((Fintype.card V:ℝ)+1) :=
  (many_probability h.p_pos.le h.p_le A a _ _ hA).trans (h.graph_error rfl)

theorem fixed : FixedGoal := by
  intro ι V _ _ _ A a q p r s hA h
  apply fail_bound h.p_pos.le h.p_le (h.fixed A hA)
  intro R sym irr hc hm
  exact ⟨hc,h.hard sym irr hm⟩

theorem plain : PlainGoal := by
  intro V _ _ k q p r s h
  let A : Fin k → V → Prop := fun _ _ => True
  have h' : Room (Fintype.card V) (Fintype.card (Fin k)) (Fintype.card V) q p r s := by
    simpa using h
  apply fail_bound h.p_pos.le h.p_le (h'.fixed A (by simp [A]))
  intro R sym irr hc hm
  have low := h'.hard sym irr hm
  refine ⟨hc,line_bound_of_charged R h.s_pos ?_,?_⟩
  · intro F _ n π
    exact low F _ (π.proves A h.q_ge (by simp))
  · intro F _ C hh
    exact low F C (count_to_positions irr hh)

end Ramsey.Unary
