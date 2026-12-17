module
public import Ramsey.CellDag.Numerics
public import Ramsey.CellDag.RandomGoal

/-! # Simultaneous row estimates, charged by the set of exceptional vertices -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open CellTree Window

variable {m p s t : ℕ}

theorem fixed_family (r : RankGoal) (q : RatioGoal) (hv : Volumes m)
    (h : 528 ≤ rows m) {a b : ℝ} (he : Estimates (rows m) a b)
    (ht : t ≤ 81) (hs : t*2^s ≤ 100 * volume s (half m))
    (hs' : 5 ≤ s) (hp : 3200 * 2^m * bill m ≤ 2^p * (2^s)^2)
    (c : Bool) (T : Finset (Vert m)) (hT : T.card = 2^p) :
    (𝔼 g : RG m, flag (T ⊆ exceptions g c t)) ≤ (1/2:ℝ)^bill m := by
  let P : Matrix m → Prop := fun X => T ⊆ exceptions (Function.curry X) c t
  have e : (𝔼 X, flag (P X)) = 𝔼 g : RG m, flag (T ⊆ exceptions g c t) :=
    Fintype.expect_equiv (Equiv.curry _ _ _) _ _ (fun _ => rfl)
  rw [← e]
  refine bit_tail (uses_touched T c) (changes_damage T c)
    (a:=T.card * (2:ℝ)^s/10) (δ:=T.card * (2:ℝ)^s/20)
    (n:=2*(T.card:ℝ)*2^m) ?_ ?_ (by positivity) ?_ ?_ ?_
  · exact_mod_cast touched_size T
  · rw [hT]; positivity
  · exact fun X hX => loss_lower r q hv ht hs (Function.curry X) c T hX
  · exact (add_le_add_left (mean_damage T c h he) _).trans (threshold hs' _)
  · rw [hT]; exact pays hp

theorem uniform_family (r : RankGoal) (q : RatioGoal) (hv : Volumes m)
    (h : 528 ≤ rows m) {a b : ℝ} (he : Estimates (rows m) a b)
    (ht : t ≤ 81) (hs : t*2^s ≤ 100 * volume s (half m))
    (hs' : 5 ≤ s) (hp : 3200 * 2^m * bill m ≤ 2^p * (2^s)^2) (c : Bool) :
    (𝔼 g : RG m, flag (¬(exceptions g c t).card ≤ 2^p)) ≤ (1/2:ℝ)^(m*2^m+m) := by
  let E := fun (g : RG m) => ¬(exceptions g c t).card ≤ 2^p
  let F := fun (T : Finset (Vert m)) g => T.card = 2^p ∧ T ⊆ exceptions g c t
  have hc (g) (hg : E g) : ∃ T, F T g := by
    obtain ⟨T,h₁,h₂⟩ := exists_subset_card_eq (lt_of_not_ge hg).le
    exact ⟨T,h₂,h₁⟩
  refine (flag_union_bound (δ:=(1/2:ℝ)^bill m) E F hc ?_).trans ?_
  swap
  · rw [Fintype.card_finset,card_vert,Nat.cast_pow,Nat.cast_ofNat,bill,pow_add,← mul_assoc,
      ← mul_pow]
    norm_num
  intro T
  by_cases hT : T.card = 2^p
  · simpa only [F,hT,true_and] using fixed_family r q hv h he ht hs hs' hp c T hT
  simp [F,flag,hT]

theorem single_at (r : RankGoal) (q : RatioGoal) (hv : Volumes m)
    (hm : 100000000 ≤ m) {a b : ℝ} (he : Estimates (rows m) a b) (c : Bool) :
    (𝔼 g : RG m, flag (¬(exceptions g c 81).card ≤ ordinaryCap m ∨
      ¬(exceptions g c 65).card ≤ rareCap m)) ≤ 2 * (1/2:ℝ)^(m*2^m+m) := by
  have h : 528 ≤ rows m := by unfold rows;omega
  have hx := roots_slack m hm
  have h₁ := uniform_family r q hv h he (le_refl 81) hv.near
    (by unfold largeWidth;omega)
    (paid (p:=2*roots m+roots m/100) hm (by unfold largeWidth; omega)) c
  have h₂ := uniform_family r q hv h he (by decide : 65 ≤ 81) hv.rare
    (by unfold tinyWidth;omega)
    (paid (p:=roots m+roots m/100) hm (by unfold tinyWidth; omega)) c
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro g _
  unfold ordinaryCap rareCap flag
  split_ifs <;> norm_num
  tauto

theorem single (r : RankGoal) (q : RatioGoal) (v : BandsGoal) : SingleGoal := by
  have ht : Tendsto rows atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with m h
    unfold rows
    omega
  filter_upwards [eventually_ge_atTop 100000000,v,ht.eventually estimates] with m hm hv h
  obtain ⟨a,b,he⟩ := h
  exact single_at r q hv hm he

end Ramsey.CellDag
