module
public import Ramsey.CoreLocal.OneEdge

/-! # Telescoping an independent product over at most six edges -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype I] {T : Finset I} {W J K : Table I V}

/-- On each pair the change is a scalar multiple of the centered update. -/
def Perturbs (W J K : Table I V) : Prop :=
  ∀ i j, i ≠ j → ∃ c : ℝ, |c| ≤ 1 ∧ ∀ a b,
    J i j a b - K i j a b = c * (W i j a b - 1)

private def select (S : Finset (I × I)) (J K : Table I V) : Table I V :=
  fun i j a b => if (i,j) ∈ S then J i j a b else K i j a b

private theorem switch_one {i j : I} {S : Finset (I × I)}
    (he : (i,j) ∈ edges T) (hs : (i,j) ∉ S) (z : I → V) :
    pairs (select (insert (i,j) S) J K) T z - pairs (select S J K) T z =
    (J i j (z i) (z j) - K i j (z i) (z j)) *
      terms (select S J K) ((edges T).erase (i,j)) z := by
  have equp : terms (select (insert (i,j) S) J K) ((edges T).erase (i,j)) z =
      terms (select S J K) ((edges T).erase (i,j)) z := by
    refine prod_congr rfl fun e h => ?_
    obtain ⟨x, y⟩ := e
    simp [select, (mem_erase.mp h).1]
  have split (H : Table I V) :
      pairs H T z = H i j (z i) (z j) * terms H ((edges T).erase (i,j)) z :=
    (mul_prod_erase (edges T) (fun e => H e.1 e.2 (z e.1) (z e.2)) he).symm
  rw [split, split, equp, sub_mul]
  simp [select, hs]

variable [Fintype V] {p : I → V → ℝ} {k η D : ℝ}

theorem replace_pairs (hp : ∀ i, Dist (p i) k) (hc : CutAll W k η D)
    (he : 0 ≤ η+D*k) (ht : T.card ≤ 4) (hj : ∀ i j a b, |J i j a b| ≤ 2)
    (hk : ∀ i j a b, |K i j a b| ≤ 2) (hchange : Perturbs W J K) :
    |independent p (pairs J T) - independent p (pairs K T)| ≤ 24576*(η+D*k) := by
  have aux (S : Finset (I × I)) (hs : S ⊆ edges T) :
      |independent p (pairs (select S J K) T) - independent p (pairs K T)| ≤
        (S.card:ℝ) * (4096*(η+D*k)) := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 : select ∅ J K = K := by funext i j a b; simp [select]
      simp [h0]
    | @insert e S hedge ih =>
      obtain ⟨i,j⟩ := e
      have hmem := hs (mem_insert_self _ _)
      have hs' : S ⊆ edges T := fun _ h => hs (mem_insert_of_mem h)
      have hb (i j : I) (a b : V) : |select S J K i j a b| ≤ 2 := by
        unfold select
        split
        · exact hj _ _ _ _
        · exact hk _ _ _ _
      obtain ⟨c, hcoef, heq⟩ := hchange i j (edge_ne hmem)
      refine (abs_sub_le _ (independent p (pairs (select S J K) T)) _).trans ?_
      rw [card_insert_of_notMem hedge, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm
        ((S.card:ℝ) * (4096*(η+D*k)))]
      refine add_le_add ?_ (ih hs')
      rw [← independent_sub]
      simp_rw [switch_one hmem hedge, heq]
      exact edge_error hp hc ht hmem hb hcoef
  have eq : pairs (select (edges T) J K) T = pairs J T := by
    funext z
    refine prod_congr rfl fun e hm => ?_
    obtain ⟨i,j⟩ := e
    simp [select, hm]
  have h := aux (edges T) (Subset.refl _)
  rw [eq] at h
  have hcard : ((edges T).card:ℝ) ≤ 6 := by exact_mod_cast edges_small ht
  exact h.trans ((mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) he)).trans_eq (by ring))

theorem pairs_mass (hp : ∀ i, Dist (p i) k) (hW : CoreFlow.Matrix W) (hc : CutAll W k η D)
    (he : 0 ≤ η+D*k) (ht : T.card ≤ 4) :
    independent p (pairs W T) ≤ 1 + 24576*(η+D*k) := by
  let K : Table I V := fun _ _ _ _ => 1
  have hj (i j a b) : |W i j a b| ≤ 2 :=
    (abs_of_nonneg (hW.lo _ _ _ _)).trans_le (hW.hi _ _ _ _)
  have ht' : Perturbs W W K := fun i j _ => ⟨1, by norm_num, fun a b => by simp [K]⟩
  have h := replace_pairs hp hc he ht hj (by simp [K]) ht'
  have h1 : pairs K T = (fun _ => 1) := by funext; simp [pairs, K]
  rw [h1, (productLaw_of_dist hp).const] at h
  linarith only [(abs_le.mp h).2]

end Ramsey.CoreLocal
