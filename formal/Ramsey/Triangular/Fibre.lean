module
public import Ramsey.Triangular.Classes

/-! # A direct union bound for the preliminary monochromatic sets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
variable {t n : ℕ}

theorem small_fibre (d : Bool) (a : Addr (t-1)) :
    Fintype.card {p : Lab t 1 // coord p d = a} ≤ 2^(t-1) := by
  let f (p : {p : Lab t 1 // coord p d = a}) := coord p.val (!d)
  have hi : Function.Injective f := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ he
    have hh : coord u d = coord v d := hu.trans hv.symm
    change coord u (!d) = coord v (!d) at he
    apply Subtype.ext
    funext i
    have h₀ : i = (0 : Fin 1) := Subsingleton.elim _ _
    change u i = v i
    rw [h₀]
    apply Subtype.ext
    apply Prod.ext
    · cases d
      · exact he
      · exact hh
    · apply Prod.ext
      · cases d
        · exact hh
        · exact he
      · exact Subsingleton.elim _ _
  simpa [Addr,Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective f hi

def share (t : ℕ) : ℝ := 4 / (2:ℝ)^(t-1)

theorem card_mark {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P] :
    (∑ p, mark (P p)) = (Fintype.card {p // P p} : ℝ) := by
  rw [Fintype.card_subtype, ← mul_one ((univ.filter P).card:ℝ), ← nsmul_eq_mul, ← sum_const,
    sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : P i <;> simp [hi]

theorem fibre_probability (ht : 2 ≤ t) (d : Bool) (a : Addr (t-1)) :
    (𝔼 p : Lab t 1, mark (coord p d = a)) ≤ share t := by
  have := cells_nonempty (t-1) 0 (by omega)
  have hv : 0 < (Fintype.card (Lab t 1):ℝ) := by positivity
  have hh : 2 * (Fintype.card (Lab t 1):ℝ) =
      2^(t-1) * (2^(t-1) - 1) := by
    simp only [Lab,Fintype.card_fun,Fintype.card_fin,pow_one]
    simpa using cell_card (t-1) 0
  have hu : (2:ℝ) ≤ 2^(t-1) := by
    exact_mod_cast (show 2 ≤ 2^(t-1) from Nat.le_self_pow (by omega) _)
  have hf : (Fintype.card {p : Lab t 1 // coord p d = a} : ℝ) ≤ 2^(t-1) := by
    exact_mod_cast small_fibre d a
  rw [Fintype.expect_eq_sum_div_card,card_mark,share,div_le_div_iff₀ hv
    (by positivity : 0 < (2:ℝ)^(t-1))]
  apply le_trans (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (2:ℝ)^(t-1)))
  linarith only [hh,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^(t-1))]

theorem class_probability (ht : 2 ≤ t) (d : Bool) (a : Addr (t-1)) (T : Site n) :
    (𝔼 x : Single n t, mark (∀ i ∈ T, coord (x i) d = a)) ≤ (share t)^T.card := by
  have := cells_nonempty (t-1) 0 (by omega)
  let f (i : Fin n) (v : Lab t 1) := if i ∈ T then mark (coord v d = a) else 1
  have hf (x : Single n t) : mark (∀ i ∈ T, coord (x i) d = a) = ∏ i, f i (x i) := by
    rw [mark_all]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ T <;> simp [f,hi]
  have he (i : Fin n) : (𝔼 v, f i v) =
      if i ∈ T then (𝔼 v : Lab t 1, mark (coord v d = a)) else (1:ℝ) := by
    by_cases hi : i ∈ T <;> simp [f,hi]
  simp_rw [hf]
  rw [avg_product]
  simp_rw [he]
  rw [prod_ite_mem,univ_inter,prod_const]
  exact pow_le_pow_left₀ (expect_nonneg (fun _ _ => mark_nonneg _)) (fibre_probability ht d a) _

theorem inClass_probability (ht : 2 ≤ t) (T : Site n) :
    (𝔼 x : Single n t, 𝔼 y, mark (inClass x y T)) ≤
      (4*(2:ℝ)^(t-1)) * ((share t)^T.card * two (-edges T.card)) := by
  let I := Bool × Bool × Addr (t-1)
  let G (i : I) (z : Single n t × Paint n) :=
    (∀ j ∈ T, coord (z.1 j) i.2.1 = i.2.2) ∧ ColourLoad.Same (pairs T) z.2 i.1
  let Q (z : Single n t × Paint n) := inClass z.1 z.2 T
  have hu (z) (hz : Q z) : ∃ i, G i z := by
    obtain ⟨b,d,a,h⟩ := hz
    exact ⟨(b,d,a),h⟩
  have hh (i : I) : (𝔼 z, mark (G i z)) ≤ (share t)^T.card * two (-edges T.card) := by
    rw [←univ_product_univ,expect_product]
    simp only [G,mark_and,←mul_expect,ColourLoad.avg_same,←expect_mul,ColourLoad.pair_card]
    exact mul_le_mul_of_nonneg_right (class_probability ht _ _ T) (tp _).le
  have hv := mark_union Q G hu hh
  rw [←univ_product_univ,expect_product] at hv
  have hI : (Fintype.card I : ℝ) = 4*2^(t-1) := by
    simp [I,Addr,ZMod.card]
    ring
  rwa [hI] at hv

end Ramsey.Triangular
