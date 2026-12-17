module
public import Ramsey.Window.Shear

/-! # Missing a color produces a symmetric word erased on unordered pairs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Local (left right Rich)
open Parity (coord_V)
open Channel (block block_iff)
open BinaryRamsey

variable {m r : ℕ}

theorem symmetrize {g : RG m} (h : ¬Rich g r) :
    ∃ c, ∃ f ∈ symmetric m r, f ≠ 0 ∧ ∀ z, f z ≠ 0 → Bad g c z := by
  unfold Rich at h
  push Not at h
  obtain ⟨f,hf,hn,c,hc⟩ := h
  by_cases he : ∀ z, f (rev z) = f z
  · exact ⟨c,f,⟨hf,he⟩,hn,hc⟩
  have hm : (f ∘ rev) ∈ V (Pair m) r :=
    Redundant.pull_V rev (fun j => coord_V (Sum.swap j)) hf
  have hz : f ∘ rev - f ≠ 0 := fun hs => he (fun z => congrFun (sub_eq_zero.mp hs) z)
  refine ⟨c,_,⟨sub_mem hm hf,?_⟩,hz,?_⟩
  · intro z
    simp only [Pi.sub_apply,comp_apply,rev_rev,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  intro z ht
  by_cases h₀ : f z = 0
  · have hb := hc (rev z) (by simpa only [Pi.sub_apply,comp_apply,h₀,sub_zero] using ht)
    change right z = left z ∨ edge g (right z) (left z) ≠ c at hb
    exact hb.imp Eq.symm (by simp [edge,Bool.xor_comm])
  exact hc z h₀

def erased (c : Bool) (x : Ix m → Bool) := fun i => xor (x i) c
def graphBits (g : RG m) := fun i : Ix m => edge g i.val.1 i.val.2

theorem cover (ht : 2^m < 2^(2*m-r)) (g : RG m) (h : ¬Rich g r) :
    ∃ c, block (S m r) (erased c (graphBits g)) = true := by
  obtain ⟨c,f,hf,hn,hc⟩ := symmetrize h
  refine ⟨c,(block_iff _ _).mpr ⟨cut m f,⟨f,hf,rfl⟩,fun e => hn (cut_inj ht hf e),?_⟩⟩
  intro i hi
  by_contra hn'
  have he : graphBits g i ≠ c := (hc (arg i) hn').resolve_left (diff i)
  exact he (by simpa [erased] using hi)

theorem uniform_bit (g : (Ix m → Bool) → ℝ) :
    (𝔼 f : RG m, g (graphBits f)) = 𝔼 x, g x := by
  let _ := (Fintype.equivFin (Vert m)).linearOrder
  exact expect_upperEdges g

theorem missing (ht : 2^m < 2^(2*m-r)) :
    (𝔼 g : RG m, flag (¬Rich g r)) ≤
      2 * 𝔼 x, flag (block (S m r) x = true) := by
  rw [← show (Fintype.card Bool : ℝ) = 2 by simp]
  refine flag_union_bound _ (fun c g => block (S m r) (erased c (graphBits g)) = true)
    (cover ht) ?_
  intro c
  let f := fun x => flag (block (S m r) (erased c x) = true)
  rw [show (𝔼 g : RG m, flag (block (S m r) (erased c (graphBits g)) = true)) =
      𝔼 x, f x from uniform_bit f]
  have hi : Involutive (erased (m:=m) c) := by
    intro x
    funext i
    exact (by decide : ∀ a b : Bool, xor (xor a b) b = a) _ _
  exact (Fintype.expect_bijective _ hi.bijective f _ (fun _ => rfl)).le

theorem all_names (h : (𝔼 g : RG m, flag (¬Rich g r)) ≤ (1/2:ℝ)^(m*2^m+m)) :
    (𝔼 G : SimpleGraph (Vert m), flag (∃ u : Equiv.Perm (Vert m),
      ∃ g : RG m, simple g = reindex u G ∧ ¬Rich g r)) ≤ (1/2:ℝ)^m := by
  have hu : (Fintype.card (Equiv.Perm (Vert m)):ℝ) ≤ 2^(m * 2^m) := by
    have ht : Fintype.card (Equiv.Perm (Vert m)) ≤ 2^(m * 2^m) := by
      rw [Fintype.card_perm,card_vert,pow_mul]
      exact Nat.factorial_le_pow _
    exact_mod_cast ht
  have ha : (Fintype.card (Equiv.Perm (Vert m)):ℝ) * (1/2:ℝ)^(m*2^m+m) ≤
      (1/2:ℝ)^m := by
    rw [pow_add,← mul_assoc,one_div,inv_pow,← div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hu)
  refine le_trans ?_ ha
  apply transformed_bound (fun G => ∃ g : RG m, simple g = G ∧ ¬Rich g r) reindex
  rw [← expect_simple]
  refine le_trans ?_ h
  refine expect_le_expect fun g _ => flag_mono ?_
  rintro ⟨f,he,hb⟩
  have he' : ∀ x y, edge f x y = edge g x y := by
    intro x y
    rw [Bool.eq_iff_iff, ← simple_adj, ← simple_adj, he]
  simpa only [Rich,Bad,he'] using hb

end Ramsey.Window
