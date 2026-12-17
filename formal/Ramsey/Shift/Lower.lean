module
public import Ramsey.Shift.Challenge

/-! # Every masked detector gives the same diagonal identity -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Shift
open Slice
open Parity (K)

variable {I J X A D : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype D]
  {C : X → I → Bool} {E : Rel (J × X)} {f : D → J → I → X → K}
  {p : J → A → X → K} {m : ℕ}

def table (C : X → I → Bool) (f : D → J → I → X → K) (j : J)
    (v : D × I × Bool) (z : X) : K :=
  if v.2.2 = C z v.2.1 then 0 else f v.1 j v.2.1 z

omit [Fintype J] [DecidableEq J] [Fintype D] in
theorem few (C : X → I → Bool) (f : D → J → I → X → K) (x : X) (u : D) (j : J) :
    term C (f u) x j ∈ words (table C f j) 1 := by
  have h : term C (f u) x j = ∑ i, table C f j (u,i,C x i) := by
    ext z
    rw [Finset.sum_apply]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun _ _ => word _ _

omit [DecidableEq J] in
theorem diagonal (hs : ∀ x, Accept E (fun _ => x))
    (hf : Detects C f (Accept E)) (x : X) (z : J → X) :
    diag x univ z = mask E z * ∏ u, (1 + ∑ j, term C (f u) x j (z j)) := by
  by_cases he : ∀ j, z j = x
  · obtain rfl := (funext he : z = fun _ => x)
    simp [term,Slice.diag,mask,hs]
  have hne := he
  push Not at hne
  obtain ⟨j,hj⟩ := hne
  have hz : diag x univ z = 0 := prod_eq_zero (mem_univ j) (Pi.single_eq_of_ne hj _)
  rw [hz]
  by_cases ha : Accept E z
  · have hb := mt (hf x z ha).mp he
    push Not at hb
    obtain ⟨u,hu⟩ := hb
    have h0 : 1 + ∑ j, term C (f u) x j (z j) = 0 :=
      (show ∀ v : K, v ≠ 0 → 1+v=0 by decide) _ hu
    rw [prod_eq_zero (mem_univ u) h0,mul_zero]
  simp [mask,ha]

variable [Fintype X] [Fintype A]

theorem necessary (hm : 2^24 ≤ m) (hi : Fintype.card I ≤ 3*m)
    (hj : Fintype.card J = scale m) (hx : Fintype.card X = 2^(64*scale m))
    (ha : Fintype.card A ≤ 1026*scale m)
    (hs : ∀ x, Accept E (fun _ => x)) (he : ∀ ⦃u v⦄, E u v → E v u)
    (hp : LinearLinks E p) (hf : Detects C f (Accept E)) :
    scale m * (level m+1) ≤ Fintype.card D := by
  by_contra! hd
  have h := bound (q:=table C f) (D:=D) (r:=level m) (by rwa [hj])
    (mask_low he hp) fun x => ⟨_,few C f x,diagonal hs hf x⟩
  rw [hx,hj] at h
  refine (insufficient hm _ _ ha ?_).not_ge h
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  exact Nat.mul_le_mul (hd.le.trans (cap hm)) (Nat.mul_le_mul_right _ hi)

end Ramsey.Shift
