module
public import Ramsey.Margin.Challenge
public import Ramsey.Edits
public import Ramsey.Robust

/-! # Transport an event from the base graph to all graphs in an unordered edit ball -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
open scoped symmDiff
variable {m b n : ℕ} {g h : RG m}


theorem edit_of_cost (hc : edgeCost g h n) : Edit n (simple g) (simple h) := by
  obtain ⟨D,hd,hs⟩ := hc
  have hn : (D : Set (Vert m × Vert m)).ncard ≤ n := by
    rw [Set.ncard_coe_finset]
    exact_mod_cast hd
  unfold Edit
  refine le_trans ?_ ((Set.ncard_image_le (f:=uncurry Sym2.mk)).trans hn)
  refine Set.ncard_le_ncard ?_
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hne : edge g x y ≠ edge h x y := by
      intro h'
      have hh : (simple g).Adj x y ↔ (simple h).Adj x y := by rw [simple_adj,simple_adj,h']
      rw [symmDiff_def] at he
      rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact h₂ (hh.mp h₁)
      exact h₂ (hh.mpr h₁)
    rcases hs _ _ hne with hv|hv
    · exact ⟨(x,y),hv,rfl⟩
    exact ⟨(y,x),hv,Sym2.eq_swap⟩

theorem price_of_radius (hm : m = 8*b) (hn : 2048*b*(b+1)*n ≤ Scale.scale b) :
    (Fintype.card (Fin n → Vert m × Vert m):ℝ) ≤ Real.exp (Scale.exponent b / 8) := by
  have h₁ : Fintype.card (Fin n → Vert m × Vert m) = 2^(16*b*n) := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Vert,Fintype.card_bool,
      ← pow_add,← pow_mul,show m+m = 16*b by omega]
  have h₂ : (↑(16*b*n):ℝ) ≤ Scale.exponent b / 8 := by
    unfold Scale.exponent
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),le_div_iff₀ (by positivity)]
    have h : (2048:ℝ)*b*(b+1)*n ≤ Scale.scale b := by exact_mod_cast hn
    push_cast
    linarith
  have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [h₁,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (pow_le_pow_left₀ (by norm_num) ht _) ?_
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.exp_le_exp.mpr h₂

theorem transfer (hm : m = 8*b) (hn : 2048*b*(b+1)*n ≤ Scale.scale b)
    (good : RG m → Prop) (congr : ∀ g h, simple g = simple h → good g → good h)
    (risk : (𝔼 g, flag (¬ good g)) ≤ Real.exp (-(Scale.exponent b / 4))) :
    (𝔼 g, flag (¬ ∀ h, edgeCost g h n → good h)) ≤ Real.exp (-(Scale.exponent b / 8)) := by
  let bad := fun G => ¬ ∀ g, simple g = G → good g
  have hb : (𝔼 G, flag (bad G)) ≤ Real.exp (-(Scale.exponent b / 4)) := by
    rw [← expect_simple]
    exact le_trans (expect_le_expect fun g _ => flag_mono
      (fun hf hg => hf (fun h he => congr g h he.symm hg))) risk
  have ht := BinaryRamsey.transformed_bound bad (editPerm (L:=n)) hb
  rw [← expect_simple] at ht
  refine le_trans ?_ (ht.trans ((mul_le_mul_of_nonneg_right
    (price_of_radius hm hn) (Real.exp_pos _).le).trans ?_))
  · refine expect_le_expect fun g _ => flag_mono fun hf => ?_
    by_contra! h
    apply hf
    intro w hw
    obtain ⟨p,hp⟩ := edit_cover (edit_of_cost hw)
    exact h p w hp.symm
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end Ramsey.Margin
