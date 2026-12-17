module
public import Ramsey.CellDag.Drive
public import Ramsey.CellDag.SelectGoal
public import Ramsey.Near.Optima

/-! # Shared input lines and the matching lower bound -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey Local CellTree

variable {m w n u : ℕ} {g : RG m}

theorem lookup_all (term : TerminalGoal) (sel : SelectionGoal) (lens : LensGoal)
    (hm : 32 ≤ m) (hV : Volumes m) (hw : Covers w) (hp : 0 < w) (hr : RowsOk g)
    {L : Rows g n} {R : Finset (Position m)} (hR : R.card = roots m) {H}
    (h : Cached R L H) : Solve L Set.univ (budget m w) := by
  have hd := degree_pos hm
  obtain ⟨⟨J,hJ⟩,hi⟩ := lens m hm hV
  have hv := h.vacant hm
  refine sel m w hm hV g n L R J hR hJ hv hr ?_
  intro c T v p ht hp' hsp
  obtain ⟨I,hI⟩ := hi p hp' _ hsp
  refine drive_all hd hv hJ hw hp hp' (I:=I) hI.freq hI.large (Closed.centre hd c T v) ?_
  intro D hD hc hs
  choose a ha using hs
  exact term m hm g n L R H h c T v ht (fun i => I (a i))
    (fun i => hI.large _) (fun i => hI.small _) D hc hD (fun x hx i => ha i x hx)

theorem from_core (term : TerminalGoal) (sel : SelectionGoal) (lens : LensGoal)
    (batch : BatchGoal) (hm : 32 ≤ m) (hV : Volumes m)
    (hw : Covers w) (hp : 0 < w) (hr : RowsOk g)
    (hu : u ∈ Core.coreSizes (Core.signed g)) :
    ∃ n, n ≤ 2*u + 2*roots m*(3*m)*(2^m)^2 + budget m w ∧
      Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) (degree m) n) := by
  have hr' : roots m ≤ (univ : Finset (Position m)).card := by
    rw [card_univ,Fintype.card_fin]
    exact (Nat.sqrt_le_self m).trans (by omega)
  obtain ⟨R,_,hR⟩ := exists_subset_card_eq hr'
  obtain ⟨U,hU,hc⟩ := Near.of_core hu
  obtain ⟨n,L,H,hn,h⟩ := batch m hm hV g U hc R
  rw [hU,hR] at hn
  obtain ⟨q,hq,hQ⟩ := (lookup_all term sel lens hm hV hw hp hr hR h).finish
  exact ⟨q,by omega,hQ⟩

theorem lower (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (d n : ℕ) (h : Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) d n)) :
    2*u ≤ n+1 := by
  obtain ⟨π⟩ := h
  let ρ : ResPC (ramseyInputs (Positions m) (ZMod 2) g) (d+1) n :=
    ⟨π.line,fun i P hP => (π.bound i P hP).trans (Nat.le_succ _),π.rule,π.root⟩
  have := Near.eq_lower hu (by omega : 1 ≤ d+1) ⟨ρ⟩
  omega

theorem complete (term : TerminalGoal) (sel : SelectionGoal) (lens : LensGoal)
    (batch : BatchGoal) (hm : 32 ≤ m) (hV : Volumes m)
    (hw : Covers w) (hp : 0 < w) (hb : budget m w + 1 ≤ (2^m)^2)
    {G : SimpleGraph (Vert m)} (ht : Mass.Tight m G)
    (hr : ∀ g : RG m, simple g = G → RowsOk g) : Typical G := by
  obtain ⟨u,hu,hl,_⟩ := Core.typical_minimum ht
  refine ⟨u,hu,hl,fun g hg => ?_⟩
  obtain ⟨v,hv,hv',_⟩ := Core.least_exists g (hg.symm ▸ ht.1.1)
  rw [hg] at hv'
  obtain rfl := hu.unique hv'
  obtain ⟨q,hq,hQ⟩ := from_core term sel lens batch hm hV hw hp (hr _ hg) hv.1
  refine ⟨lower hv,q,?_,hQ⟩
  have h₁ : 1 ≤ roots m := Nat.le_sqrt.mpr (by omega)
  have h₂ : (2^m)^2 ≤ 2*m*roots m*(2^m)^2 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold excess
  linarith

theorem assembled (term : TerminalGoal) (sel : SelectionGoal) (lens : LensGoal)
    (batch : BatchGoal) (row : RowsGoal) (vol : BandsGoal) (rect : CoverGoal)
    (fee : PriceGoal) : Goal := by
  obtain ⟨w,hp,hw⟩ := rect
  filter_upwards [eventually_ge_atTop 65536,row,vol,fee w hp] with m hm hr hv hb
  rw [show (10:ℝ) = 4+6 by norm_num,add_mul]
  refine le_trans ?_ (add_le_add (Mass.tight_typical hm) hr)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro G _
  have good := fun (ht : ∀ u : Equiv.Perm (Vert m), Mass.Tight m (reindex u G))
      (hh : ∀ u : Equiv.Perm (Vert m), ∀ g : RG m, simple g = reindex u G → RowsOk g)
      (u : Equiv.Perm (Vert m)) =>
    complete term sel lens batch (by omega : 32 ≤ m) hv hw hp hb (ht u) (hh u)
  unfold flag
  split_ifs <;> norm_num
  grind

end Ramsey.CellDag
