module
public import Ramsey.CoreLocal.Cut
public import Ramsey.CoreLocal.Pairs
public import Ramsey.CoreLocal.Product

/-! # Replacing one edge while all other edge factors are fixed -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} {J W : Table I V} {T : Finset I} {i j : I}

def terms (J : Table I V) (F : Finset (I × I)) (z : I → V) : ℝ :=
  ∏ e ∈ F, J e.1 e.2 (z e.1) (z e.2)

theorem terms_bound {F : Finset (I × I)} (hf : F.card ≤ 6)
    (hb : ∀ i j a b, |J i j a b| ≤ 2) (z : I → V) : |terms J F z| ≤ 64 := by
  unfold terms
  rw [abs_prod]
  calc
    _ ≤ ∏ _e ∈ F, (2:ℝ) := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hb _ _ _ _
    _ ≤ (2:ℝ)^6 := by rw [prod_const]; exact pow_le_pow_right₀ (by norm_num) hf
    _ = _ := by norm_num

private theorem terms_fixed {F : Finset (I × I)}
    (h : ∀ e ∈ F, e.1 ≠ i ∧ e.2 ≠ i) (J : Table I V) (z : I → V) (v : V) :
    terms J F (Function.update z i v) = terms J F z := by
  refine prod_congr rfl fun e he => ?_
  rw [Function.update_of_ne (h e he).1, Function.update_of_ne (h e he).2]

variable [Fintype I]

theorem edge_ne (h : (i,j) ∈ edges T) : i ≠ j :=
  fun he => (mem_edges.mp h).2.2.ne (congrArg (Fintype.equivFin I) he)

/-- After deleting ij, split all remaining factors into two sets. The first
set avoids j, and the second avoids i because no reverse ij can occur. -/
private theorem split_terms (he : (i,j) ∈ edges T) (ht : T.card ≤ 4)
    (hb : ∀ i j a b, |J i j a b| ≤ 2) (z : I → V) :
    ∃ f g : V → ℝ, (∀ a, |f a| ≤ 64) ∧ (∀ b, |g b| ≤ 64) ∧
      ∀ a b, terms J ((edges T).erase (i,j)) (Function.update (Function.update z j b) i a) =
        f a * g b := by
  let F := (edges T).erase (i,j)
  let left := fun e : I × I => e.1 ≠ j ∧ e.2 ≠ j
  let L := F.filter left
  let R := F.filter fun e => ¬left e
  have hn := edge_ne he
  have hl (e) (h : e ∈ L) : e.1 ≠ j ∧ e.2 ≠ j := (mem_filter.mp h).2
  have hr (e) (h : e ∈ R) : e.1 ≠ i ∧ e.2 ≠ i := by
    obtain ⟨a,b⟩ := e
    obtain ⟨hF, h'⟩ := mem_filter.mp h
    obtain ⟨hne, hed⟩ := mem_erase.mp hF
    have ho := (mem_edges.mp hed).2.2
    have ho' := (mem_edges.mp he).2.2
    simp only [left, ne_eq, not_and_or, not_not] at h'
    change a ≠ i ∧ b ≠ i
    rcases h' with rfl | rfl
    · exact ⟨hn.symm, fun h => (ho'.trans (h ▸ ho)).false⟩
    · exact ⟨fun h => hne (by rw [h]), hn.symm⟩
  have hs : F.card ≤ 6 := card_erase_le.trans (edges_small ht)
  refine ⟨fun a => terms J L (Function.update z i a), fun b => terms J R (Function.update z j b),
    fun _ => terms_bound ((card_filter_le _ _).trans hs) hb _,
    fun _ => terms_bound ((card_filter_le _ _).trans hs) hb _, ?_⟩
  intro a b
  let y := Function.update (Function.update z j b) i a
  have hleft : terms J L y = terms J L (Function.update z i a) := by
    unfold y
    rw [Function.update_comm hn.symm]
    exact terms_fixed hl _ _ _
  have hright : terms J R y = terms J R (Function.update z j b) := terms_fixed hr _ _ _
  simp only [← hleft, ← hright]
  exact (prod_filter_mul_prod_filter_not F left (fun e => J e.1 e.2 (y e.1) (y e.2))).symm

variable [Fintype V] {p : I → V → ℝ} {k η D c : ℝ}

theorem edge_error (hp : ∀ i, Dist (p i) k) (hc : CutAll W k η D)
    (ht : T.card ≤ 4) (he : (i,j) ∈ edges T) (hb : ∀ i j a b, |J i j a b| ≤ 2)
    (hcoef : |c| ≤ 1) :
    |independent p (fun z => c * (W i j (z i) (z j) - 1) * terms J ((edges T).erase (i,j)) z)| ≤
      4096*(η+D*k) := by
  have h := productLaw_of_dist hp
  rw [resample_inside p i (h.mass i), resample_inside p j (h.mass j)]
  refine (h.abs _).trans (h.mean fun z => ?_)
  obtain ⟨f, g, hf, hg, heq⟩ := split_terms he ht hb z
  have hn := edge_ne he
  have hcg (v : V) : |c * g v| ≤ 64 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hcoef).trans (hg v)
  have hpair := cut_pair (hc i j hn) (hp i) (hp j) (by norm_num) (by norm_num) hf hcg
  refine le_trans (le_of_eq ?_) (hpair.trans_eq (by ring))
  apply congrArg abs
  refine sum_congr rfl fun b _ => congrArg (p j b * ·) ?_
  refine sum_congr rfl fun a _ => ?_
  simp only [heq, Function.update_self, Function.update_of_ne hn.symm]
  ring

end Ramsey.CoreLocal
