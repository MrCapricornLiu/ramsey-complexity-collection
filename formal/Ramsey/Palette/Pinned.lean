module
public import Ramsey.Palette.Alternating

@[expose] public section

/-! # Pinning rows in a witness for every intermediate number of colours -/

noncomputable section
open Function Equiv Finset
namespace Ramsey.Palette

variable {ι C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {T D J : Finset ι} {R B : Finset C} {U : Submodule F (C → F)}

variable {P S : Finset ι} {i : ι} {α : ι → C}

/-- Pin the entries in P, leaving the other coordinates unrestricted. -/
def impose (α : ι → C) (P : Finset ι) (f : Arr ι C F) : Arr ι C F :=
  fun x => (∏ j ∈ P, mask id (α j) (x j)) * f x

theorem impose_low_mix (hi : i ∉ P) (hd : ∀ j ∈ P, j ∉ D)
    {f : Arr ι C F} (hl : f ∈ low U i) (hm : f ∈ mix U (board id R) S D) :
    impose α P f ∈ low U i ∧ impose α P f ∈ mix U (board id R) S D := by
  induction P using Finset.induction_on with
  | empty =>
    rw [show impose α ∅ f = f from by ext x; simp [impose]]
    exact ⟨hl,hm⟩
  | @insert j P hj ih =>
    have hn : j ≠ i := fun e => hi (e ▸ mem_insert_self j P)
    obtain ⟨hp,hq⟩ := ih (fun h => hi (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h))
    have he : impose α (insert j P) f = gate j (mask id (α j)) (impose α P f) := by
      funext x
      rw [impose,prod_insert hj,gate_apply,mul_assoc]
      rfl
    rw [he]
    exact ⟨gate_low _ hn hp,gate_mix _ (hd j (mem_insert_self j P)) hq⟩

namespace Groups
variable (G : Groups T D R B)

def test : Arr ι C F := impose G.a (T \ D) (avoid id T B)

theorem test_id : G.test (F := F) (G.point 1) = 1 := by
  have h (j) (hj : j ∈ T) : G.point 1 j = G.a j := G.point_of hj _
  rw [test,impose,avoid_one (fun j hj => by
    rw [id_eq,h j hj]; exact (mem_sdiff.mp (G.start j hj)).2),mul_one]
  apply prod_eq_one
  intro j hj
  simp [mask,h j (mem_sdiff.mp hj).1]

variable [Fintype C]

theorem test_only (p : Perm C) (hp : p ∈ G.perms) (hn : G.test (F := F) (G.point p) ≠ 0) :
    p = 1 := by
  have ht := (G.perms_iff _).mp hp
  apply G.rigidity ht
  · intro j hj
    by_contra he
    apply hn
    rw [test,impose,prod_eq_zero hj (by simp [mask,he]),zero_mul]
  · intro j hj he
    apply hn
    rw [test,impose,avoid_zero (G.legal ht).2 hj he,mul_zero]

theorem test_outside (hu : ∀ f ∈ U, ∀ x y, f x = f y) (hj : J ⊆ T) :
    G.test ∉ mix U (board id R) T J := by
  intro h
  exact one_ne_zero ((G.alt_unique G.test_id G.test_only).symm.trans (G.alt_mix hu hj h))

end Groups

/-- The colour-only test fails throughout the nonempty range below s+j.
The witness is a pinned version of the avoidance polynomial. -/
theorem plain_failure [Fintype C] (hu : (1 : C → F) ∈ U) (hk : ∀ f ∈ U, ∀ x y, f x = f y)
    (hi : i ∈ S) (hj : J ⊆ S.erase i) (hr : S.card ≤ R.card)
    (hs : R.card < S.card + J.card) : ¬Detects U (board id R) S i J := by
  let n := R.card - (S.erase i).card
  have he := card_erase_of_mem hi
  have hs' := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  obtain ⟨D,hd,hD⟩ := Finset.exists_subset_card_eq (show n ≤ J.card by dsimp [n]; omega)
  obtain ⟨B,hb,hB⟩ := Finset.exists_subset_card_eq (show n ≤ R.card by dsimp [n]; omega)
  have he' : B.card = D.card := hB.trans hD.symm
  have hp : B.Nonempty := card_pos.mp (by unfold n at hB; omega)
  have hc : (R \ B).card = (S.erase i).card := by
    rw [card_sdiff_of_subset hb,hB]; unfold n; omega
  obtain ⟨G⟩ := groups_exist (hd.trans hj) hp hb he' hc
  obtain ⟨hl,hm⟩ := impose_low_mix (α := G.a) (P := S.erase i \ D)
    (fun h => Finset.notMem_erase _ _ (mem_sdiff.mp h).1)
    (fun _ h => (mem_sdiff.mp h).2) (avoid_low hu (Finset.notMem_erase _ _))
    (avoid_mix hu hi (hd.trans hj) he' hc (σ := id))
  intro test
  apply G.test_outside hk hj
  apply test
  exact ⟨hl, (sup_le_sup_left (show lows U D ≤ lows U J from fun _ => lows_sub hd) _) hm⟩

end Ramsey.Palette
