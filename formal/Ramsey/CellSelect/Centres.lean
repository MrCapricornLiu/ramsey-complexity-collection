module
public import Ramsey.CellSelect.Pool
public import Ramsey.CellSelect.Estimates

/-! # The two ways to fix a tuple of centre names -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellSelect
open BinaryRamsey CellTree CellDag

variable {m n w : ℕ} {g : RG m} {L : Rows g n} {R : Finset (Position m)}
  {J : Bool → Finset (Vert m)} {S : Set (Assignment m)}

/-- Data passed to the centre selection stage. All plans use the same prefix. -/
structure Setup (L : Rows g n) (R : Finset (Position m)) (J : Bool → Finset (Vert m))
    (w : ℕ) : Prop where
  pos : 1 ≤ degree m
  volumes : Volumes m
  size : R.card = roots m
  halves : Halves J
  free : Stored L ∅
  good : RowsOk g
  solve : ∀ (c : Bool) (T : Finset (Position m)) (v : Position m → Vert m) (p : ℕ),
    T ⊆ R → (p = 1 ∨ p = 2) →
    Density (CellDag.half m) (if p = 1 then 81 else 65) 100 (pool g c T v) →
    Solve L (centre c T v) (grid m w p)

/-- Branch on an actual name at position i. The predicates of the cases
are equalities, so every subplan can use its selected name as a constant. -/
theorem Setup.names (h : Setup L R J w) {k : ℕ} (hs : Closed S)
    (i : Position m) (A : Finset (Vert m)) (ha : ∀ x ∈ S, atName i x ∈ A)
    (each : ∀ z ∈ A, ∀ D ⊆ S, Closed D → (∀ x ∈ D, atName i x = z) → Solve L D k) :
    Solve L S (2*A.card*(k+1)+1) := by
  apply fixed_price h.pos h.free hs h.halves i A (fun z u => u = z)
  · exact fun x hx => ⟨_,ha x hx,rfl⟩
  exact each

/-- Once a single useful centre is available we need not inspect the
remaining positions. Use the pool of its neighbours. -/
theorem Setup.single (h : Setup L R J w) (c : Bool) (i : Position m) (hi : i ∈ R)
    (p : ℕ) (hp : p = 1 ∨ p = 2) (A : Finset (Vert m)) (hs : Closed S)
    (hc : ∀ x ∈ S, x none = c) (ha : ∀ x ∈ S, atName i x ∈ A)
    (hd : ∀ x ∈ S, Density (CellDag.half m) (if p = 1 then 81 else 65) 100
      (neighbours g c (atName i x))) :
    Solve L S (2*A.card*(grid m w p+1)+1) := by
  apply h.names hs i A ha
  intro z _ D hds _ hz
  by_cases hn : D.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hu := hd x (hds hx)
    rw [hz x hx] at hu
    apply (h.solve c {i} (fun _ => z) p (singleton_subset_iff.mpr hi) hp
      (by rwa [pool_single])).sub
    intro y hy
    exact ⟨hc y (hds hy),by simpa using hz y hy⟩
  have he : D ⊆ ∅ := fun y hy => (hn ⟨y,hy⟩).elim
  exact (h.free.free.sub he).more (Nat.zero_le _)

/-- If all positions are severe, branch only over the severe list.
The tuple v records the names in R outside the remaining set A. -/
theorem Setup.tuple (h : Setup L R J w) (c : Bool) (A : Finset (Position m))
    (ha : A ⊆ R) (hs : Closed S) (hc : ∀ x ∈ S, x none = c)
    (he : ∀ x ∈ S, ∀ i ∈ R, atName i x ∈ exceptions g c 65)
    (v : Position m → Vert m)
    (hv : ∀ x ∈ S, ∀ i ∈ R, i ∉ A → atName i x = v i) :
    Solve L S (enumerateCost m w A.card) := by
  induction A using Finset.induction_on generalizing S v with
  | empty =>
    rw [card_empty]
    apply Solve.more _ (enumerate_start m w)
    apply (h.solve c R v 1 (Subset.refl _) (.inl rfl)
      (pool_full h.volumes h.good c h.size v)).sub
    exact fun x hx => ⟨hc x hx,fun i hi => hv x hx i hi (notMem_empty _)⟩
  | @insert i A hi ih =>
    obtain ⟨hir,har⟩ := insert_subset_iff.mp ha
    rw [card_insert_of_notMem hi]
    apply Solve.more _ (enumerate_step m w A.card)
    have hcost : 2*(exceptions g c 65).card*(enumerateCost m w A.card+1)+1 ≤
        2*rareCap m*(enumerateCost m w A.card+1)+1 := by
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.good.severe c))) _
    apply Solve.more _ hcost
    apply h.names hs i _ (fun x hx => he x hx i hir)
    intro z _ D hds hD hz
    apply ih har hD (fun x hx => hc x (hds hx)) (fun x hx => he x (hds hx)) (update v i z)
    intro x hx j hj hj'
    by_cases hji : j = i
    · subst j
      rw [update_self,hz x hx]
    rw [update_of_ne hji]
    exact hv x (hds hx) j hj (fun e => (mem_insert.mp e).elim hji hj')

end Ramsey.CellSelect
