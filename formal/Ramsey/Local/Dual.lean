module
public import Ramsey.Local.Model
public import Ramsey.Grading

@[expose] public section

/-! # Local polynomial pieces by Reed–Muller duality

Over the two-element field, the coefficient of a squarefree monomial in a
point indicator is the product of the complemented bits outside its support.
Applying a linear functional to that expansion gives the dual degree bound.
-/

noncomputable section
open scoped Classical
open Finset MvPolynomial

namespace Ramsey.Local
open Parity (K Func V coord)

variable {σ : Type} {r d : ℕ}

def negMon (s : Finset σ) : Func σ :=
  fun x => ∏ i ∈ s, if x i then 0 else 1

theorem negMon_mem (s : Finset σ) : negMon s ∈ V σ s.card := by
  let P : MvPolynomial σ K := ∏ i ∈ s, (1 - X i)
  have hd : P.totalDegree ≤ s.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (g := fun _ => 1) fun i _ =>
      (totalDegree_sub _ _).trans (by simp)).trans (by simp)
  have he : booleanEval P = negMon s := by
    funext x
    dsimp only [P]
    rw [booleanEval, map_prod]
    refine prod_congr rfl fun i _ => ?_
    cases hi : x i <;> simp [hi]
  rw [← he]
  exact booleanEval_mem_rm _ hd

variable [Fintype σ]

theorem point_expansion (w : σ → Bool) :
    Pi.single w (1 : K) =
      ∑ s ∈ (univ : Finset σ).powerset, negMon (univ \ s) w • bitMon K s := by
  funext x
  rw [Finset.sum_apply]
  calc
    _ = ∏ i, ((if x i then (1 : K) else 0) + (if w i then 0 else 1)) := by
      have hb : ∀ a b : Bool, (if a then (1 : K) else 0) + (if b then 0 else 1) =
          if a = b then 1 else 0 := by decide
      simp [hb, Pi.single_apply, Fintype.prod_ite_zero, funext_iff]
    _ = _ := by
      rw [Finset.prod_add]
      refine sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl

/-- Multiplication by an affine form costs one degree. In particular, this
bound also covers the case where the primal code is the whole cube. -/
private theorem dual_mul_mem (φ : Module.Dual K (Func σ))
    (hφ : ∀ f ∈ V σ d, φ f = 0) (hdeg : Fintype.card σ ≤ r + d)
    {L : Func σ} (hL : L ∈ V σ 1) :
    (fun x => φ (Pi.single x 1)) * L ∈ V σ r := by
  have he : (fun x => φ (Pi.single x 1)) =
      ∑ s ∈ (univ : Finset σ).powerset, φ (bitMon K s) • negMon (univ \ s) := by
    funext x
    rw [point_expansion, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun s _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [he, sum_mul]
  refine Submodule.sum_mem _ fun s hs => ?_
  by_cases hsd : s.card ≤ d
  · rw [hφ _ (Parity.bitMon_V hsd), zero_smul, zero_mul]
    exact Submodule.zero_mem _
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ (Parity.V_mono σ ?_ (Parity.mul_V (negMon_mem _) hL))
  rw [card_sdiff_of_subset (mem_powerset.mp hs), card_univ]
  have := card_le_univ s
  omega

/-- If every nonzero word of degree at most `r` meets `B`, we can interpolate
at one point while prescribing zero everywhere outside `B` except that point. -/
private theorem point_mem (B : (σ → Bool) → Prop)
    (hit : ∀ f ∈ V σ r, f ≠ 0 → ∃ x, f x ≠ 0 ∧ B x)
    (hdeg : Fintype.card σ ≤ r + d) (z : σ → Bool) :
    Pi.single z (1 : K) ∈ V σ d ⊔ vanish K (fun x => x = z ∨ ¬B x) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have ha := (Submodule.mem_dualAnnihilator φ).mp hφ
  have hd : ∀ f ∈ V σ d, φ f = 0 := fun _ hf => ha _ (Submodule.mem_sup_left hf)
  -- An affine factor kills the exceptional point but preserves any other
  -- specified nonzero coordinate of the dual word.
  have ho (w : σ → Bool) (hw : w ≠ z) : φ (Pi.single w 1) = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    let L := coord i - (coord i z) • (1 : Func σ)
    have hL : L ∈ V σ 1 := Submodule.sub_mem _ (Parity.coord_V _)
      (Submodule.smul_mem _ _ (Parity.one_V _ _))
    have hwL : L w ≠ 0 := by
      cases hw' : w i <;> cases hz' : z i <;> simp [L, coord, hw', hz'] at hi ⊢
    by_contra hn
    have hne : (fun x => φ (Pi.single x 1)) * L ≠ 0 :=
      fun h0 => mul_ne_zero hn hwL (congrFun h0 w)
    obtain ⟨x, hx, hxB⟩ := hit _ (dual_mul_mem φ hd hdeg hL) hne
    change φ (Pi.single x 1) * L x ≠ 0 at hx
    by_cases hxz : x = z
    · subst x
      simp [L] at hx
    have hzero : φ (Pi.single x 1) = 0 := by
      apply ha
      apply Submodule.mem_sup_right
      intro y hy
      have hyx : y ≠ x := by
        rintro rfl
        exact hy.elim hxz (fun h => h hxB)
      exact Pi.single_eq_of_ne hyx _
    exact hx (by rw [hzero, zero_mul])
  -- A word orthogonal to constants cannot be supported on a singleton.
  have hone := hd _ (Parity.one_V σ d)
  have he : ∑ x : σ → Bool, Pi.single x (1 : K) = 1 := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← he, map_sum, Fintype.sum_eq_single z ho] at hone
  exact hone

/-- A nonzero low-degree test meets the opposite off-diagonal color, hence
the set of bad pairs for this selector. Dual interpolation covers that set. -/
theorem Rich.pieces {m r d : ℕ} {g : RG m} (h : Rich g r) (hdeg : 2*m ≤ r+d) :
    Pieces g d := by
  intro c z hz
  have hit : ∀ f ∈ V (Pair m) r, f ≠ 0 → ∃ x, f x ≠ 0 ∧ Bad g c x := by
    intro f hf hn
    obtain ⟨x, hx, hx'⟩ := h f hf hn (!c)
    refine ⟨x, hx, Or.inr ?_⟩
    intro he
    exact hx' (Or.inr (by rw [he]; cases c <;> decide))
  have hcard : Fintype.card (Pair m) ≤ r + d := by
    simpa [Pair, two_mul] using hdeg
  obtain ⟨f, hf, u, hu, he⟩ := Submodule.mem_sup.mp (point_mem _ hit hcard z)
  obtain ⟨P, hP, rfl⟩ := Parity.V_rep hf
  have heval (w : Point m) (hw : w = z ∨ ¬Bad g c w) :
      booleanEval P w = (Pi.single z 1 : Point m → K) w := by
    have e := congrFun he w
    rw [Pi.add_apply, hu w hw, add_zero] at e
    exact e
  refine ⟨P, hP, (heval z (Or.inl rfl)).trans (Pi.single_eq_same _ _), ?_⟩
  intro w hw
  by_contra hb
  have hwz : w ≠ z := fun e => hb (e.symm ▸ hz)
  rw [heval w (Or.inr hb), Pi.single_eq_of_ne hwz] at hw
  exact zero_ne_one hw

end Ramsey.Local
