module
public import Ramsey.Shift.Lower
public import Ramsey.Shift.Upper

/-! # Matching order of the masked detector bounds -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Shift
open Slice

variable {m d s : ℕ}

theorem cost (hm : 2^24 ≤ m) (hs : s ≤ 3*m) :
    (Nat.log 2 m+1) * (32*scale m*(s/width (scale m)+1)) ≤ m^2 := by
  obtain ⟨ha,hl,hu⟩ := scale_bounds hm
  let w := width (scale m)
  have hw : w ≤ m := by
    have h := Nat.log_lt_self 2 (by omega : scale m ≠ 0)
    unfold w width
    omega
  have he : m < 2^(18+w*3) := by
    rw [pow_add,pow_mul (2:ℕ) w 3]
    exact hu.trans_le (Nat.mul_le_mul_left _ (slots (show 1 ≤ scale m by omega)).1.le)
  have hd : Nat.log 2 m+1 ≤ 21*w := by
    have h := Nat.log_lt_of_lt_pow (by omega : m ≠ 0) he
    have : 1 ≤ w := by unfold w width; omega
    omega
  have hi : w*(s/w+1) ≤ 4*m := by
    rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.mul_div_le s w
    omega
  calc
    _ ≤ 21*w*(32*scale m*(s/w+1)) := Nat.mul_le_mul_right _ hd
    _ = 672*scale m*(w*(s/w+1)) := by ring
    _ ≤ 672*scale m*(4*m) := Nat.mul_le_mul_left _ hi
    _ = (2688*scale m)*m := by ring
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)

theorem need (hm : 2^24 ≤ m) (h : scale m*(level m+1) ≤ d) :
    m^2 < 2^36*(Nat.log 2 m+1)*d := by
  obtain ⟨ha,_,hu⟩ := scale_bounds hm
  have hl : scale m < digits m*(level m+1) :=
    Nat.lt_mul_div_succ _ (by unfold digits; omega)
  calc
    _ < (2^18*scale m)^2 := Nat.pow_lt_pow_left hu (by decide)
    _ = 2^36*(scale m*scale m) := by ring
    _ ≤ 2^36*(scale m*(digits m*(level m+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl.le)
    _ = 2^36*(Nat.log 2 m+1)*(scale m*(level m+1)) := by unfold digits; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem solution : Goal := by
  intro m hm I J X A _ _ _ _ C E p hi hj hx ha hc hs he hp
  have hjp : 1 ≤ Fintype.card J := by rw [hj]; have := (scale_bounds hm).1; omega
  obtain ⟨d,⟨f,hf⟩,hd⟩ := upper I J X C hc hjp
  have he' : d ∈ lengths C (Accept E) := ⟨f,fun x z _ => hf x z trivial⟩
  let S := lengths C (Accept E)
  have hmin : IsLeast S (sInf S) := ⟨Nat.sInf_mem ⟨d,he'⟩,fun _ h => Nat.sInf_le h⟩
  refine ⟨_,hmin,need hm ?_,?_⟩
  · obtain ⟨g,hg⟩ := hmin.1
    simpa only [Fintype.card_fin] using necessary hm hi hj hx ha hs he hp hg
  rw [hj] at hd
  exact (Nat.mul_le_mul_left _ ((hmin.2 he').trans hd)).trans (cost hm hi)

end Ramsey.Shift
