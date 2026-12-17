module
public import Ramsey.CellDag.Mean

/-! # The row deficit as a function of the independent table bits -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open CellRank Window

variable {m : ℕ}

abbrev Input (m : ℕ) := Vert m × Vert m
abbrev Matrix (m : ℕ) := Input m → Bool

def touched (T : Finset (Vert m)) :=
  T ×ˢ (univ : Finset (Vert m)) ∪ (univ : Finset (Vert m)) ×ˢ T

def loss (u : Vert m) (c : Bool) (g : RG m) : ℝ :=
  gap (high m) (picked (readEdge g ∘ (fun v => (u,v))) c)

def damage (T : Finset (Vert m)) (c : Bool) (X : Matrix m) :=
  ∑ u ∈ T, loss u c (curry X)

theorem touched_size (T : Finset (Vert m)) :
    (touched T).card ≤ 2*T.card*2^m := by
  refine (card_union_le _ _).trans ?_
  rw [card_product,card_product,card_univ,card_vert]
  exact le_of_eq (by ring)

theorem uses_touched (T : Finset (Vert m)) (c : Bool) :
    Uses (touched T) (damage T c) := by
  intro X Y h
  refine sum_congr rfl fun u hu => ?_
  unfold loss
  have e : (readEdge (curry X) ∘ (fun v => (u,v))) =
      (readEdge (curry Y) ∘ (fun v => (u,v))) := by
    funext v
    simp [readEdge,edge,Function.curry,h (u,v) (by simp [touched,hu]),h (v,u) (by simp [touched,hu])]
  rw [e]

theorem loss_flip (u : Vert m) (c : Bool) (X : Matrix m) (i : Input m) :
    |loss u c (curry X) - loss u c (curry (toggle i X))| ≤
      (if u = i.1 then 1 else 0) + (if u = i.2 then 1 else 0) := by
  let S := picked (readEdge (curry X) ∘ fun v => (u,v)) c
  let T := picked (readEdge (curry (toggle i X)) ∘ fun v => (u,v)) c
  have eq (v) (h₁ : (u,v) ≠ i) (h₂ : (v,u) ≠ i) : v ∈ S ↔ v ∈ T := by
    have e₁ : toggle i X (u,v) = X (u,v) := (toggle_apply _ _ _).trans (ite_eq_right h₁)
    have e₂ : toggle i X (v,u) = X (v,u) := (toggle_apply _ _ _).trans (ite_eq_right h₂)
    unfold S T picked
    rw [mem_filter,mem_filter]
    simp only [comp_apply,readEdge,Function.curry,edge,e₁,e₂]
  let j := if u = i.1 then i.2 else i.1
  have hj (v) (h : v ≠ j) : v ∈ S ↔ v ∈ T := by
    apply eq
    · rintro rfl; simp [j] at h
    · rintro rfl
      by_cases e : u = v <;> simp [j,e] at h
  by_cases e : u = i.1 ∨ u = i.2
  · have h₁ : (gap (high m) S : ℝ) ≤ gap (high m) T + (1:ℝ) := by
      exact_mod_cast gap_flip (high m) j S T hj
    have h₂ : (gap (high m) T : ℝ) ≤ gap (high m) S + (1:ℝ) := by
      exact_mod_cast gap_flip (high m) j T S (fun v h => (hj v h).symm)
    change |(gap (high m) S : ℝ) - gap (high m) T| ≤ _
    refine le_trans (b:=1) (abs_le.mpr ⟨by linarith,by linarith⟩) ?_
    split_ifs <;> norm_num
    tauto
  push Not at e
  have h : S = T := Finset.ext fun v => eq v (fun h => e.1 (congrArg Prod.fst h))
    (fun h => e.2 (congrArg Prod.snd h))
  change |(gap (high m) S : ℝ) - gap (high m) T| ≤ _
  rw [h,sub_self,abs_zero]
  positivity

theorem changes_damage (T : Finset (Vert m)) (c : Bool) : Changes (damage T c) := by
  intro i X
  rw [damage,damage,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun u _ => loss_flip u c X i)).trans ?_)
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  split_ifs <;> norm_num

theorem mean_damage (T : Finset (Vert m)) (c : Bool) (h : 528 ≤ rows m)
    {a b : ℝ} (he : Estimates (rows m) a b) :
    (𝔼 X, damage T c X) ≤ T.card := by
  rw [show (𝔼 X, damage T c X) = 𝔼 g : RG m, ∑ u ∈ T, loss u c g from
    Fintype.expect_equiv (Equiv.curry _ _ _) _ _ (fun _ => rfl)]
  rw [expect_sum_comm]
  refine (sum_le_card_nsmul T _ (1:ℝ) ?_).trans (by simp)
  intro u _
  have hp : Injective (fun v : Vert m => (u,v)) := fun _ _ h => congrArg Prod.snd h
  exact (word_uniform hp (fun _ _ h => congrArg Prod.fst h)
    (fun x => (gap (high m) (picked x c) : ℝ))).le.trans (mean_picked m c h he)

end Ramsey.CellDag
