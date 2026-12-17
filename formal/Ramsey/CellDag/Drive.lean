module
public import Ramsey.CellDag.Segment

/-! # From one segment to all 3m positions -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey CellTree

variable {m n w p : ℕ} {g : RG m} {L : Rows g n} {S : Set (Assignment m)}
    {J : Bool → Finset (Vert m)}

def progressPrice (m w p t : ℕ) :=
  choices w p ^ t * (tests m + t * nodes w)

theorem progress_step (m w p t : ℕ) :
    choices w p * progressPrice m w p t + nodes w ≤ progressPrice m w p (t+1) := by
  unfold progressPrice
  have h : nodes w ≤ (choices w p)^(t+1) * nodes w :=
    Nat.le_mul_of_pos_left _ (by unfold choices; positivity)
  calc
    _ ≤ choices w p * (choices w p ^ t * (tests m+t*nodes w)) +
        (choices w p)^(t+1) * nodes w := Nat.add_le_add_left h _
    _ = _ := by rw [pow_succ]; ring

def FixedOn (I : Fin 10000 → Finset (Vert m)) (U : Finset (Position m))
    (S : Set (Assignment m)) : Prop :=
  ∀ i ∉ U, ∃ j, ∀ x ∈ S, atName i x ∈ I j

theorem drive (hd : 1 ≤ degree m) (hv : Stored L ∅) (hJ : Halves J)
    (hw : Covers w) (hp : p = 1 ∨ p = 2)
    {I : Fin 10000 → Finset (Vert m)} (freq : ∀ v, rate p ≤ (members I v).card)
    (he : ∀ j, Interp (degree m-1) (I j))
    (t : ℕ) (U : Finset (Position m)) (hu : U.card ≤ t*(300*w))
    (hs : Closed S) (hfix : FixedOn I U S)
    (hbase : ∀ D ⊆ S, Closed D → (∀ i, ∃ j, ∀ x ∈ D, atName i x ∈ I j) →
      Solve L D (tests m)) :
    Solve L S (progressPrice m w p t) := by
  induction t generalizing S U with
  | zero =>
    have hem : U = ∅ := card_eq_zero.mp (by omega)
    subst U
    simp only [progressPrice,pow_zero,zero_mul,add_zero,one_mul]
    exact hbase S Set.Subset.rfl hs (fun i => hfix i (by simp))
  | succ t ih =>
    obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (min_le_left U.card (300*w))
    have hb : B.card ≤ 300*w := hc.le.trans (min_le_right _ _)
    apply Solve.more _ (progress_step m w p t)
    refine segment hd hv hJ hw hp freq B hb hs ?_
    intro a
    have hrest : (U \ B).card ≤ t*(300*w) := by
      rw [card_sdiff_of_subset hB,hc]
      rw [add_mul,one_mul] at hu
      omega
    refine ih (U \ B) hrest (closed_rectangle hd hs he B a) ?_ ?_
    · intro i h
      by_cases hi : i ∈ B
      · exact ⟨a ⟨i,hi⟩,fun x hx => hx.2 ⟨i,hi⟩⟩
      obtain ⟨j,hj⟩ := hfix i fun h' => h (mem_sdiff.mpr ⟨h',hi⟩)
      exact ⟨j,fun x hx => hj _ hx.1⟩
    intro D hD
    exact hbase D fun _ hx => (hD hx).1

theorem segments_enough (m : ℕ) (hw : 0 < w) :
    (univ : Finset (Position m)).card ≤ segments m w * (300*w) := by
  rw [card_univ,Fintype.card_fin]
  have h := Nat.lt_mul_div_succ m (show 0 < 100*w by positivity)
  unfold segments
  nlinarith

theorem drive_all (hd : 1 ≤ degree m) (hv : Stored L ∅) (hJ : Halves J)
    (hw : Covers w) (hw' : 0 < w) (hp : p = 1 ∨ p = 2)
    {I : Fin 10000 → Finset (Vert m)} (freq : ∀ v, rate p ≤ (members I v).card)
    (he : ∀ j, Interp (degree m-1) (I j))
    (hs : Closed S)
    (hbase : ∀ D ⊆ S, Closed D → (∀ i, ∃ j, ∀ x ∈ D, atName i x ∈ I j) →
      Solve L D (tests m)) :
    Solve L S (grid m w p) :=
  drive hd hv hJ hw hp freq he (segments m w) univ (segments_enough m hw') hs
    (by simp [FixedOn]) hbase

end Ramsey.CellDag
