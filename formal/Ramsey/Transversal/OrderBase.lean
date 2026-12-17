module
public import Ramsey.Transversal.OrderEnergy

/-! # Ties and truncation in the preliminary order -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Transversal.OrderProof

variable {I U : Type} [Fintype I] [Fintype U] {b : I → I → ℝ}
  {m β L κ x : ℝ}

/-- Charge equal priorities to both endpoints. -/
def hit (t s : ℕ) : ℝ := if t ≤ s then 1 else 0

theorem hit_nonneg (t s : ℕ) : 0 ≤ hit t s := by
  unfold hit
  split <;> norm_num

def load (b : I → I → ℝ) (L : ℝ) (T : I → U → ℕ) (i : I) (u : U) : ℝ :=
  L * ∑ j, b i j * (𝔼 v, hit (T i u) (T j v))

theorem load_nonneg (hb : ∀ i j, 0 ≤ b i j) (hL : 0 ≤ L)
    (T : I → U → ℕ) (i : I) (u : U) : 0 ≤ load b L T i u :=
  mul_nonneg hL (sum_nonneg fun j _ =>
    mul_nonneg (hb i j) (expect_nonneg fun _ _ => hit_nonneg _ _))

/-- Values below κ will have zero density in the tilted experiment. -/
def fill (κ x : ℝ) : ℝ := if κ ≤ 1 - κ - x then 1 - κ - x else 0

theorem fill_lower (hκ : 0 < κ) (x : ℝ) : 1 - 2*κ - x ≤ fill κ x := by
  unfold fill
  split <;> linarith

theorem fill_range (hκ : 0 < κ) (hx : 0 ≤ x) : 0 ≤ fill κ x ∧ fill κ x ≤ 1 := by
  unfold fill
  split <;> constructor <;> linarith

theorem fill_active (h : fill κ x ≠ 0) : κ ≤ fill κ x ∧ fill κ x = 1 - κ - x := by
  by_cases hc : κ ≤ 1 - κ - x
  · rw [fill,ite_eq_left hc]
    exact ⟨hc,rfl⟩
  · exact False.elim (h (ite_eq_right hc))

private def weak (H a c : ℕ) : ℝ :=
  𝔼 u : Fin H, 𝔼 v : Fin H, hit (a+u.val) (c+v.val)

private theorem tie (H a c : ℕ) [NeZero H] :
    weak H a c ≤ strict H a c + 1/H := by
  have point (u v : Fin H) :
      hit (a+u.val) (c+v.val) = (if a+u.val < c+v.val then (1:ℝ) else 0) +
        (if a+u.val = c+v.val then (1:ℝ) else 0) := by
    unfold hit
    split_ifs <;> norm_num <;> omega
  have tie_one (u : Fin H) :
      (𝔼 v : Fin H, if a+u.val = c+v.val then (1:ℝ) else 0) ≤ 1/H := by
    have h : #{v : Fin H | a+u.val = c+v.val} ≤ 1 := by
      apply card_le_one.mpr
      intro v hv w hw
      have hv' := (mem_filter.mp hv).2
      have hw' := (mem_filter.mp hw).2
      exact Fin.ext (by omega)
    rw [Fintype.expect_eq_sum_div_card,sum_boole,Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  unfold weak strict
  simp_rw [point,expect_add_distrib]
  exact add_le_add le_rfl (expect_le univ_nonempty fun u _ => tie_one u)

private theorem load_bound (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ 2/m)
    (hm : 1 ≤ m) (hL : 0 < L) (hκ : 0 < κ) (H : ℕ) [NeZero H]
    (hH : 2 * Fintype.card I * L / κ < H)
    (A : I → ℕ) (i : I)
    (hi : (∑ j, b i j * strict H (A i) (A j)) ≤ β + κ/L) :
    (𝔼 u, load b L (fun j (v : Fin H) => A j + v.val) i u) ≤ L*β + 2*κ := by
  have hh : (0:ℝ) < H := by exact_mod_cast (NeZero.pos H)
  have point (j : I) :
      b i j * weak H (A i) (A j) ≤ b i j * strict H (A i) (A j) + 2/H := by
    have hbj : b i j ≤ 2 := (hb i j).2.trans (div_le_self (by norm_num) hm)
    refine (mul_le_mul_of_nonneg_left (tie H _ _) (hb i j).1).trans ?_
    rw [mul_add,← mul_div_assoc,mul_one]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hbj hh.le)
  have hs := sum_le_sum (s := univ) fun j _ => point j
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have hcost : L * (Fintype.card I * (2/(H:ℝ))) ≤ κ := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hh]
    linarith only [(div_lt_iff₀ hκ).mp hH]
  have hstrict := mul_le_mul_of_nonneg_left hi hL.le
  rw [mul_add,mul_div_cancel₀ _ hL.ne'] at hstrict
  unfold load
  rw [← mul_expect,expect_sum_comm]
  simp_rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left hs hL.le).trans ?_
  linarith only [hstrict,hcost]

/-- A finite preliminary distribution with enough mass in every row. -/
theorem preliminary (hdiag : ∀ i, b i i = 0) (hsymm : ∀ i j, b i j = b j i)
    (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ 2/m) (hB : Budget b β)
    (hm : 1 ≤ m) (hL : 0 < L) (hκ : 0 < κ) (hslack : 1/L + L*β + 4*κ < 1)
    (H : ℕ) [NeZero H] (hH : 2 * Fintype.card I * L / κ < H) :
    ∃ T : I → Fin H → ℕ, ∀ i, 1/L ≤ 𝔼 u, fill κ (load b L T i u) := by
  obtain ⟨A,hA⟩ := shifts hdiag hsymm (fun i j => (hb i j).1) hB H (div_pos hκ hL)
  let T := fun i (u : Fin H) => A i + u.val
  refine ⟨T,fun i => ?_⟩
  have hx : (𝔼 u, load b L T i u) ≤ L*β + 2*κ := load_bound hb hm hL hκ H hH A i (hA i)
  refine le_trans (b := 𝔼 u, (1 - 2*κ - load b L T i u)) ?_
    (expect_le_expect fun _ _ => fill_lower hκ _)
  rw [expect_sub_distrib,Fintype.expect_const]
  linarith only [hx,hslack]

end Ramsey.Transversal.OrderProof
