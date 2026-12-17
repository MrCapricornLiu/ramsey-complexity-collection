module
public import Ramsey.Transversal.AmbientGoal

/-! # Uniform counts from a tested reservoir

The parameters of the reservoir test are common to all position counts.
Once the test succeeds, each pair may choose its own sign and list embeddings.
For any admissible family, the induced density bounds give a plan, and
the sampling bound with this plan yields the required number of solutions.
-/

@[expose] public section
noncomputable section
open Real Finset Filter
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace DenseProof

variable {I V : Type} [Fintype V] {D : I → I → V → V → Prop} {g : BitsGraph V}
  {K T : ℕ} {η c L κ u δ ρ U : ℝ}

private theorem symmetric (hs : ∀ i j x y, D i j x y ↔ D j i y x) (m : ℝ) (i j : I) :
    charges D m i j = charges D m j i := by
  by_cases hij : i = j
  · subst j
    rfl
  have hd : density (D i j) = density (D j i) := by
    unfold density
    rw [expect_comm]
    exact expect_congr rfl fun y _ => expect_congr rfl fun x _ =>
      congrArg flag (propext (hs i j x y))
  simp [charges, hij, Ne.symm hij, hd]

private theorem bounded [Nonempty V] (D : I → I → V → V → Prop) {m : ℝ}
    (hm : 0 < m) (i j : I) : 0 ≤ charges D m i j ∧ charges D m i j ≤ 2/m := by
  have h : 0 ≤ 2/m := by positivity
  unfold charges
  split
  · exact ⟨le_rfl, h⟩
  have lo : 0 ≤ density (D i j) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  have hi : density (D i j) ≤ 1 := by
    refine expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => ?_
    unfold flag
    split <;> norm_num
  exact ⟨mul_nonneg h lo, mul_le_of_le_one_right h hi⟩

/-- Both budgets sum over ordered pairs of distinct positions. The factor
`2 / m` in `charges` changes the budget parameter from `c` to `2*c`. -/
private theorem budget (hd : Induced D c) (hm : 0 < bits (Fintype.card V)) :
    Budget (charges D (bits (Fintype.card V))) (2*c) := by
  intro S
  let m := bits (Fintype.card V)
  calc
    _ = (2/m) * (∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else density (D i j)) := by
      simp only [charges, m, mul_sum, mul_ite, mul_zero]
    _ ≤ (2/m) * (2*c*m*S.card) :=
      mul_le_mul_of_nonneg_left (hd S) (div_nonneg (by norm_num) hm.le)
    _ = _ := by
      have : 0 < m := hm
      field_simp

private theorem fill_in {W : Type} {g : BitsGraph W}
    (fc : FillGoal) (hK : 1 ≤ K) (hV : K ≤ Fintype.card V)
    (hδ : 0 < δ) (hT : 2 < (T : ℝ)*δ^2) (ht : ∀ s, UniformTests (reservoir g s) K T δ)
    (ha : Ambient g D) (i j : I) (hij : i ≠ j) : CanFill (D i j) K δ := by
  obtain ⟨a, b, s, h⟩ := ha.2 i j hij
  refine fc (H := fun x y => reservoir g s (a x) (b y)) hK hV hδ hT ?_ h
  exact fun f f' => ht s (f.trans a) (f'.trans b)

private theorem fill (fc : FillGoal) (hK : 1 ≤ K) (hV : K ≤ Fintype.card V)
    (hδ : 0 < δ) (hT : 2 < (T : ℝ)*δ^2) (ht : ∀ s, UniformTests (reservoir g s) K T δ)
    (ha : Admissible g D) (i j : I) (hij : i ≠ j) : CanFill (D i j) K δ := by
  refine fill_in fc hK hV hδ hT ht ⟨ha.1, ?_⟩ i j hij
  intro i j hij
  obtain ⟨a, b, s, h⟩ := ha.2 i j hij
  exact ⟨a.toEmbedding, b.toEmbedding, s, h⟩

private theorem count_of_fill [Fintype I] [Nonempty I] [Nonempty V]
    (ord : OrderGoal) (samp : SamplingGoal) (hc : 0 ≤ c)
    (E : Enough (Fintype.card V) (Fintype.card I) K T η c L κ u δ ρ U)
    (hs : ∀ i j x y, D i j x y ↔ D j i y x) (hd : Induced D c)
    (hf : K ≤ Fintype.card V → ∀ i j, i ≠ j → CanFill (D i j) K δ) :
    (Fintype.card V : ℝ)^((1-η)*(Fintype.card I : ℝ)) ≤ (number D : ℝ) := by
  have hm := zero_lt_one.trans_le E.ctrl.m_one
  obtain ⟨P⟩ := ord (charges D (bits (Fintype.card V))) (bits (Fintype.card V)) (2*c) L κ u
    (fun i => by simp [charges]) (symmetric hs _) (bounded D hm) (budget hd hm)
    E.ctrl.m_one (by positivity) E.limits.1 E.ctrl.pos E.ctrl.le E.limits.2.1 E.limits.2.2
    E.tilt
  have hV : K ≤ Fintype.card V := (Nat.le_mul_of_pos_left K (by decide : 0 < 2)).trans E.room
  exact E.count (number D) (samp D E.ctrl hs (hf hV) P)

private theorem count [Fintype I] [Nonempty I] [Nonempty V]
    (fc : FillGoal) (ord : OrderGoal) (samp : SamplingGoal) (hc : 0 ≤ c)
    (E : Enough (Fintype.card V) (Fintype.card I) K T η c L κ u δ ρ U)
    (ht : ∀ s, UniformTests (reservoir g s) K T δ)
    (ha : Admissible g D) (hd : Induced D c) :
    (Fintype.card V : ℝ)^((1-η)*(Fintype.card I : ℝ)) ≤ (number D : ℝ) :=
  count_of_fill ord samp hc E ha.1 hd (fun hV =>
    fill fc E.ctrl.size hV E.ctrl.prec E.accuracy ht ha)

theorem count_in {W : Type} {g : BitsGraph W} [Fintype I] [Nonempty I] [Nonempty V]
    (fc : FillGoal) (ord : OrderGoal) (samp : SamplingGoal) (hc : 0 ≤ c)
    (E : Enough (Fintype.card V) (Fintype.card I) K T η c L κ u δ ρ U)
    (ht : ∀ s, UniformTests (reservoir g s) K T δ)
    (ha : Ambient g D) (hd : Induced D c) :
    (Fintype.card V : ℝ)^((1-η)*(Fintype.card I : ℝ)) ≤ (number D : ℝ) :=
  count_of_fill ord samp hc E ha.1 hd (fun hV =>
    fill_in fc E.ctrl.size hV E.ctrl.prec E.accuracy ht ha)

private theorem flag_le {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · simp [flag, hp, h hp]
  · rw [flag, ite_eq_right hp]
    exact ite_nonneg zero_le_one le_rfl

/-- The reservoir event is tested in the ambient graph. Its target probability
and all the counting parameters are measured against the list length n. -/
theorem transfer {W : Type} [Fintype W] {n : ℕ} (res : ReservoirGoal)
    (P : BitsGraph W → Prop) (E : Enough n 1 K T η c L κ u δ ρ U)
    (hw : n ≤ Fintype.card W) (hfail : failure (Fintype.card W) K T δ ≤ 1/(n:ℝ))
    (good : ∀ g, (∀ s, UniformTests (reservoir g s) K T δ) → P g) :
    (𝔼 g : BitsGraph W, flag (¬ P g)) ≤ 1/(n:ℝ) := by
  refine le_trans ?_ ((res W E.ctrl.size (E.room.trans hw) E.tests E.ctrl.prec E.large).trans hfail)
  exact expect_le_expect fun g _ => flag_le (mt (good g))

end DenseProof

theorem dense_of_all (res : ReservoirGoal) (fc : FillGoal) (ord : OrderGoal)
    (samp : SamplingGoal) (asym : AsymptoticGoal) : DenseGoal := by
  intro η c hη hη' hc hc'
  obtain ⟨b, hb, h⟩ := asym η c hη hη' hc hc'
  refine ⟨b, hb, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hparam hn
  intro V _ hV
  subst n
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨K, T, L, κ, u, δ, ρ, U, hE⟩ := hparam
  -- At k = 1 we can read off the common test parameters and failure bound.
  have E := hE 1 le_rfl (by
    rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast hn) hb.le)
  refine DenseProof.transfer res (fun g : BitsGraph V => Plentiful g b η c) E le_rfl E.law ?_
  intro g ht I _ _ hk D ha hd
  exact DenseProof.count fc ord samp hc (hE _ Fintype.card_pos hk) ht ha hd

end Ramsey.Transversal
