module
public import Ramsey.CellDag.Lookup

/-! # Amortising the search for a covering rectangle -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey CellTree

variable {m n w p k : ℕ} {g : RG m} {L : Rows g n} {S : Set (Assignment m)}
    {J : Bool → Finset (Vert m)}

theorem lookup_price {a b c : ℕ} (e : a+2 = c) (hb : b ≤ 300*w) :
    2^((a+2)*b)-1 ≤ 2^(c*(300*w+1)) := by
  rw [e]
  exact (Nat.sub_le _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))

theorem segment (hd : 1 ≤ degree m) (hv : Stored L ∅) (hJ : Halves J)
    (hw : Covers w) (hp : p = 1 ∨ p = 2)
    {I : Fin 10000 → Finset (Vert m)} (freq : ∀ v, rate p ≤ (members I v).card)
    (B : Finset (Position m)) (hb : B.card ≤ 300*w) (hs : Closed S)
    (h : ∀ a, Solve L (restrictTo S I B a) k) :
    Solve L S (choices w p * k + nodes w) := by
  obtain ⟨A,hA⟩ := hw p hp B (by rwa [Fintype.card_coe])
  have step : ∀ q (Q : Rows g q), L.Extends Q →
      (∀ j, Stored Q (restrictTo S I B (A j))) → Solve Q S (nodes w) := by
    intro q Q hQ hD
    have base : ∀ U ⊆ S, UniformOn I B U → Stored Q U := by
      intro U hU hu
      by_cases he : U.Nonempty
      · obtain ⟨x,hx⟩ := he
        obtain ⟨j,hj⟩ := hA (fun i => members I (atName i x)) (fun _ => freq _)
        apply (hD j).mono
        intro y hy
        refine ⟨hU hy,fun i => ?_⟩
        have ht : A j i ∈ members I (atName i y) := by
          rw [hu y hy x hx i i.property]
          exact hj i
        exact (mem_filter.mp ht).2
      exact (hv.later hQ).mono (Set.not_nonempty_iff_eq_empty.mp he).subset
    exact (lookup hd (hv.later hQ) hJ I B hs base).more
      (lookup_price (c:=10002) (by decide : 10000+2 = 10002) hb)
  have ht := share (fun j => restrictTo S I B (A j)) (fun j => h _) step
  rwa [Fintype.card_fin] at ht

end Ramsey.CellDag
