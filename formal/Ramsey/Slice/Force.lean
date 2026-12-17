module
public import Ramsey.Slice.Size

/-! # The excess bound from a layout with low-rank links -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset Module
namespace Ramsey.Slice
open Parity (K Func)

variable {m u s w : ℕ} {g : RG m}
variable {I J X A : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype X] [Fintype A]
    {C : X → I → Bool} {E : Rel (J × X)} {p : J → A → X → K}

theorem force (hm : 2^24 ≤ m) (hi : Fintype.card I + Fintype.card J + 1 = 3*m)
    (hj : Fintype.card J = scale m) (hx : Fintype.card X = 2^(64*scale m))
    (ha : Fintype.card A ≤ 1026*scale m)
    (L : Layout g C E) (he : ∀ ⦃u v⦄, E u v → E v u) (hp : LinearLinks E p)
    (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (h : s ∈ Critical.Counts (Core.inputs (Core.signed g)) w) :
    m^2 < 2^38 * (Nat.log 2 m+1) * (s-u) := by
  obtain ⟨_,⟨B,T,hB,hT,rfl⟩,hs⟩ := Critical.lower h
  have hr := Critical.rank_lower hu hB hT
  apply relative hm (d:=T.card) _ (by omega)
  by_contra! hd
  have hdim : Fintype.card (Slots I J) = Fintype.card (Positions m) := by
    simpa [Slots,Positions] using hi
  have ht : Critical.Tests T (Submodule.span K (Core.inputs (Core.signed g))) :=
    ⟨fun _ h' => Submodule.span_mono hB (hT.1 _ h'),hT.2⟩
  have hn := obstruction (r:=level m) L he hp (Fintype.equivOfCardEq hdim) ht (by rwa [hj])
  rw [hx,hj] at hn
  refine (not_lt.mpr hn) (insufficient hm _ _ ha ?_)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_prod,Fintype.card_bool]
  exact Nat.mul_le_mul (hd.le.trans (cap hm)) (Nat.mul_le_mul_right _ (by omega))

end Ramsey.Slice
