module
public import Ramsey.CellTerminal.Pool

/-! # A terminal grid requires at most one join per cached entry -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellTerminal
open BinaryRamsey Local Local.Search CellTree CellDag CellLens
open Parity (K V Func V_mono mul_V one_V)

variable {m n : ℕ} {g : RG m} {L : Rows g n} {S : Set (Assignment m)}
  {T R : Finset (Position m)} {H : Table m}

/-- A branch missing every entry is empty. Any cached line suffices there. -/
theorem empty_branch (h : Cached R L H) (hm : ∀ x ∈ S, ∀ k, ¬applies H k x) :
    Solve L S 0 := by
  obtain ⟨i,j,_⟩ := h.2.1 (fun _ => false)
  apply Stored.free
  apply (h.1 i j).mono
  intro x hx
  obtain ⟨u,w,hw⟩ := h.2.1 x
  exact (hm x hx (u,w) hw).elim

theorem two_passes (h : Cached R L H) (hs : Closed S)
    (first : ∀ k, touches T k → Testable S (applies H k))
    (second : ∀ U ⊆ S, (∀ x ∈ U, Clear H T x) →
      ∀ k, ¬touches T k → Testable U (applies H k)) :
    Solve L S (Fintype.card (Entry m)) := by
  let A := univ.filter (touches T)
  let B := univ.filter fun k => ¬ touches T k
  have he : 0 + B.card + A.card = Fintype.card (Entry m) := by
    rw [zero_add,add_comm]
    exact (card_filter_add_card_filter_not (touches T)).trans card_univ
  have cached (k : Entry m) : Stored L {x | applies H k x} := h.1 k.1 k.2
  rw [← he]
  apply scan (applies H) A hs (fun k _ => cached k)
    (fun k hk => first k (mem_filter.mp hk).2)
  intro U hu hc hm
  have clear : ∀ x ∈ U, Clear H T x := fun x hx k hk =>
    hm x hx k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  apply scan (applies H) B hc (fun k _ => cached k)
    (fun k hk => second U hu clear k (mem_filter.mp hk).2)
  intro W hw _ hmiss
  apply empty_branch h
  intro x hx k
  by_cases hk : touches T k
  · exact clear x (hw hx) k hk
  · exact hmiss x hx k (mem_filter.mpr ⟨mem_univ _,hk⟩)

theorem entries_bound (m : ℕ) : Fintype.card (Entry m) ≤ tests m := by
  unfold Entry
  rw [Fintype.card_prod,Fintype.card_fin,tests]
  have hc : Fintype.card (Pairs m) ≤ 3*m * (3*m) := by
    have h := Fintype.card_subtype_le
      (fun z : Position m × Position m => z.1 < z.2)
    simpa only [Fintype.card_prod,Position,Fintype.card_fin] using h
  have hp : m^2 ≤ (m+1)^4 :=
    (Nat.pow_le_pow_left (Nat.le_succ m) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact (Nat.mul_le_mul_right 3 hc).trans (by nlinarith)

theorem with_exact_budget (h : Cached R L H) {c : Bool} {v : Position m → Vert m}
    (ht : T ⊆ R) {I : Position m → Finset (Vert m)}
    (ha : ∀ i, Interp (degree m - 1) (I i))
    (hb : ∀ i, Interp (CellDag.half m) (I i ∩ pool g c T v))
    (hs : Closed S) (hc : S ⊆ centre c T v) (hi : ∀ x ∈ S, ∀ i, atName i x ∈ I i) :
    Solve L S (Fintype.card (Entry m)) := by
  apply two_passes (T:=T) h hs (fun k => star_test H k hc ha hi)
  intro U hu hm k hk
  exact residual_test h ht (hu.trans hc) hm hb (fun x hx => hi x (hu hx)) k hk

theorem result : TerminalGoal := by
  intro m _ g n L R H h c T v ht I ha hb S hs hc hi
  exact Solve.more (with_exact_budget h ht ha hb hs hc hi) (entries_bound m)

end Ramsey.CellTerminal
