module
public import Ramsey.Redundant.Lower

/-! # A high-degree test and a parity check for singletons -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {n : ℕ}

def H (n : ℕ) : Func (Var n) := T n + (∑ i : Fin n, R i) + ∑ p : Pair n, E p

def low (n : ℕ) : Func (Var n) := (∑ i : Fin n, P i) + D n + C n

private theorem disjoint_sum {I : Type} [Fintype I] (f : I → K)
    (hu : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    ∑ i, f i ≠ 0 ↔ ∃ i, f i ≠ 0 := by
  constructor
  · intro h
    by_contra! he
    exact h (sum_eq_zero fun i _ => he i)
  rintro ⟨i,hi⟩
  rw [sum_eq_single i (fun j _ hn => not_ne_iff.mp fun hj => hn (hu j i hj hi))
    (by simp)]
  exact hi

private theorem disjoint_add {a b : K} (hd : a ≠ 0 → b ≠ 0 → False) :
    a + b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a = 0
  · simp [ha]
  have hb := not_ne_iff.mp (hd ha)
  simp [hb]

theorem H_iff (x : Point (Var n)) : H n x ≠ 0 ↔
    Nil (data x) ∨ (g x = true ∧ (h x = true ∨ ∃ p, First (data x) p)) := by
  have hr : (∑ i : Fin n, R i x) ≠ 0 ↔
      ∃ i, g x = true ∧ h x = true ∧ Single (data x) i := by
    rw [disjoint_sum,show (∃ i, R i x ≠ 0) ↔ _ from exists_congr fun i => R_iff i x]
    intro i j hi hj
    exact ((R_iff _ _).mp hi).2.2.unique ((R_iff _ _).mp hj).2.2
  have he : (∑ p : Pair n, E p x) ≠ 0 ↔ ∃ p, g x = true ∧ First (data x) p := by
    rw [disjoint_sum,show (∃ p, E p x ≠ 0) ↔ _ from exists_congr fun p => E_iff p x]
    intro i j hi hj
    exact ((E_iff _ _).mp hi).2.unique ((E_iff _ _).mp hj).2
  have ht := T_iff x
  have htr : T n x + (∑ i : Fin n, R i x) ≠ 0 ↔
      T n x ≠ 0 ∨ (∑ i : Fin n, R i x) ≠ 0 := by
    apply disjoint_add
    intro a b
    obtain ⟨_,_,_,hs⟩ := hr.mp b
    exact hs.nonempty (ht.mp a)
  simp only [H,Pi.add_apply,Finset.sum_apply]
  rw [disjoint_add,htr,ht,hr,he]
  · have := split_data (data x)
    grind
  intro a b
  obtain ⟨_,_,hf⟩ := he.mp b
  rcases htr.mp a with hz | hr'
  · exact hf.nonempty (ht.mp hz)
  obtain ⟨i,_,_,hs⟩ := hr.mp hr'
  exact hf.multiple i hs

theorem singleton_low {x : Point (Var n)} (hg : g x = true) (hh : h x = false)
    {i} (hs : Single (data x) i) : low n x ≠ 0 := by
  have hd := not_ne_iff.mp (mt (D_iff x).mp (by simp [hg]))
  have hc := not_ne_iff.mp (mt (C_iff x).mp (by simp [hg]))
  simp only [low,Pi.add_apply,hd,hc,add_zero,Finset.sum_apply]
  rw [sum_eq_single i]
  · exact (P_iff _ _).mpr ⟨hh,hs.at_self⟩
  · exact fun j _ hn => not_ne_iff.mp (fun hj => hn ((hs j).mp ((P_iff _ _).mp hj).2))
  simp

theorem cover_two (x : Point (Var n)) : (H n + C n) x ≠ 0 ∨ low n x ≠ 0 := by
  cases hh : h x
  · cases hg : g x
    · by_cases hz : Nil (data x)
      · right
        have hd := not_ne_iff.mp (mt (D_iff x).mp (by simp [hh]))
        have hs : (∑ i : Fin n, P i x) = 0 := sum_eq_zero fun i _ =>
          not_ne_iff.mp (mt (P_iff i x).mp (by simp [hz i]))
        simpa [low,Finset.sum_apply,hs,hd] using (C_iff _).mpr ⟨hg,hh⟩
      have h0 := not_ne_iff.mp (mt (H_iff x).mp (by simp [hg,hz]))
      left
      simpa [h0] using (C_iff _).mpr ⟨hg,hh⟩
    have h0 := not_ne_iff.mp (mt (C_iff x).mp (by simp [hg]))
    rw [Pi.add_apply,h0,add_zero,H_iff]
    rcases split_data (data x) with hz | ⟨i,hi⟩ | ⟨p,hp⟩
    · exact .inl (.inl hz)
    · exact .inr (singleton_low hg hh hi)
    exact .inl (.inr ⟨hg,.inr ⟨p,hp⟩⟩)
  have h0 := not_ne_iff.mp (mt (C_iff x).mp (by simp [hh]))
  cases hg : g x
  · right
    have hs : (∑ i : Fin n, P i x) = 0 := sum_eq_zero fun i _ =>
      not_ne_iff.mp (mt (P_iff i x).mp (by simp [hh]))
    simpa [low,Finset.sum_apply,hs,h0] using (D_iff _).mpr ⟨hg,hh⟩
  left
  rw [Pi.add_apply,h0,add_zero,H_iff]
  exact .inr ⟨hg,.inl hh⟩

end Ramsey.Redundant
