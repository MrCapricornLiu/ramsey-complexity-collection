module
public import Ramsey.Signed.Toggle

/-! # A tensor product estimate for random signs with separated keys -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {Ω I : Type} [Fintype Ω] [Fintype I]

theorem abs_prod_le {α : Type} (S : Finset α) (f : α → ℝ) {a : ℝ}
    (hf : ∀ i ∈ S, |f i| ≤ a) : |∏ i ∈ S, f i| ≤ a ^ S.card := by
  rw [abs_prod, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) hf

theorem avg_pow (t : ℕ) (f : I → ℝ) :
    (𝔼 i, f i)^t = 𝔼 x : Fin t → I, ∏ j, f (x j) := by
  simpa using (avg_product (fun (_ : Fin t) i => f i)).symm

/-- Positive correlations of products permit arbitrary bounded real
coefficients to be removed in the moment upper bound. -/
theorem dominated_moment (g : Ω → I → ℝ) (w : I → ℝ) {B : ℝ}
    (hw : ∀ i, |w i| ≤ B) (t : ℕ)
    (hg : ∀ x : Fin t → I, 0 ≤ 𝔼 ω, ∏ j, g ω (x j)) :
    (𝔼 ω, (𝔼 i, w i * g ω i)^t) ≤ B^t * 𝔼 ω, (𝔼 i, g ω i)^t := by
  simp_rw [avg_pow t]
  rw [expect_comm, expect_comm (univ : Finset Ω), mul_expect]
  refine expect_le_expect fun x _ => ?_
  simp_rw [prod_mul_distrib]
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by
    simpa using abs_prod_le univ (fun j => w (x j)) (fun _ _ => hw _))) (hg x)

/-- An average of a character of a Boolean cube is nonnegative. -/
theorem phase_product_nonneg {J : Type} [Fintype J] [DecidableEq J]
    (a : I → J) :
    0 ≤ 𝔼 θ : J → Bool, ∏ i, phase (θ (a i)) := by
  let f (θ : J → Bool) := ∏ i, phase (θ (a i))
  by_cases h : ∀ θ, f θ = 1
  · change 0 ≤ 𝔼 θ, f θ
    simp [h]
  push Not at h
  obtain ⟨θ₀,h₀⟩ := h
  have he : |f θ₀| = 1 := by simp [f,abs_prod]
  have hn : f θ₀ = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he |>.resolve_left h₀
  let e : Equiv.Perm (J → Bool) :=
    Involutive.toPerm (fun θ j => θ₀ j ^^ θ j)
      (by intro θ; funext j; simp)
  have hh (θ : J → Bool) : f (e θ) = (-1) * f θ := by
    change (∏ i, phase (θ₀ (a i) ^^ θ (a i))) = _
    simp_rw [phase_xor]
    rw [prod_mul_distrib, ← hn]
  have hf := Fintype.expect_equiv e (fun θ => -1 * f θ) f (fun θ => (hh θ).symm)
  rw [← mul_expect] at hf
  change 0 ≤ 𝔼 θ, f θ
  linarith

end

section
variable {X J U : Type} [Fintype X] [Fintype J] [DecidableEq J]
  [Fintype U] [DecidableEq U]

def SplitKeys (a : J → X → U) : Prop :=
  ∀ g : J → U → ℝ, (𝔼 x, ∏ j, g j (a j x)) = ∏ j, 𝔼 u, g j u

def tensor (a : J → X → U) (θ : J → U → Bool) (x : X) : ℝ :=
  ∏ j, phase (θ j (a j x))

omit [Fintype X] in
theorem tensor_pos (a : J → X → U) (t : ℕ) (x : Fin t → X) :
    0 ≤ 𝔼 θ, ∏ i, tensor a θ (x i) := by
  unfold tensor
  simp_rw [Finset.prod_comm (s := (univ : Finset (Fin t))) (t := (univ : Finset J))]
  rw [avg_product (fun j (θ : U → Bool) => ∏ i, phase (θ (a j (x i))))]
  exact prod_nonneg fun j _ => phase_product_nonneg (fun i => a j (x i))

theorem tensor_moment [Nonempty U] {a : J → X → U} (ha : SplitKeys a)
    (w : X → ℝ) {B : ℝ} (hw : ∀ x, |w x| ≤ B) (m : ℕ) :
    (𝔼 θ, (𝔼 x, w x * tensor a θ x)^(2*m)) ≤
      B^(2*m) * ((4*(m:ℝ)/Fintype.card U)^m)^Fintype.card J := by
  refine (dominated_moment _ _ hw _ (tensor_pos a _)).trans
    (mul_le_mul_of_nonneg_left ?_ (even_nonneg _ _))
  have hs (θ : J → U → Bool) : (𝔼 x, tensor a θ x)^(2*m) =
      ∏ j, (𝔼 u, phase (θ j u))^(2*m) := by
    rw [prod_pow]
    exact congrArg (fun s : ℝ => s^(2*m)) (ha (fun j u => phase (θ j u)))
  simp_rw [hs]
  rw [avg_product (fun (_ : J) (θ : U → Bool) => (𝔼 u, phase (θ u))^(2*m)), prod_const, card_univ]
  exact pow_le_pow_left₀ (expect_nonneg fun _ _ => even_nonneg _ _)
    (avg_moment (phase_toggle U) m) _

end

section
variable {X J U : Type} [Fintype X] [Fintype J] [DecidableEq J]
  [Fintype U] [DecidableEq U] [Nonempty U]

theorem tensor_tail {a : J → X → U} (ha : SplitKeys a)
    (w : X → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ x, |w x| ≤ B)
    (m : ℕ) {δ z : ℝ} (hd : 0 < δ) (hz : 0 ≤ z)
    (hm : 4*m / (Fintype.card U : ℝ) ≤ δ^2*z) :
    (𝔼 θ, mark (B * δ^Fintype.card J < |𝔼 x, w x * tensor a θ x|)) ≤
      (z^m)^Fintype.card J := by
  rcases eq_or_lt_of_le hB with h₀|hb
  · have he (x : X) : w x = 0 := abs_nonpos_iff.mp ((hw x).trans_eq h₀.symm)
    simp [← h₀, he]
    positivity
  have hl := even_markov (fun θ => 𝔼 x, w x * tensor a θ x)
    m (B * δ^Fintype.card J) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (B * δ^Fintype.card J)^(2*m) by positivity)
  refine (hl.trans (tensor_moment ha w hw m)).trans ?_
  calc
    _ ≤ B^(2*m) * ((δ^2*z)^m)^Fintype.card J := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul δ 2 m,
        ← pow_mul δ (2*m) _, ← pow_mul δ (Fintype.card J) _, Nat.mul_comm (2*m) (Fintype.card J)]
      ring

end


end Ramsey.Signed
