module
public import Ramsey.Near.Completion

/-! # Parity checks respecting shared diagonal clauses

A coefficient at a diagonal label must be the same for the two selector
values. The selector coefficient is therefore zero on the diagonal.
For a degree bound d on all 2m+1 bits, the two checks use degrees
2m-d-1 and 2m-d. Neither check alone describes the shared input model.
-/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset Module Submodule
namespace Ramsey.Near
open Parity (K V Func coord)
open Local

variable {m r : ℕ} {g : RG m}

theorem rich (h : NoLocal g r) : Rich g r := by
  intro f hf hn c
  obtain ⟨P,hP,rfl⟩ := Parity.V_rep hf
  by_contra! ha
  apply hn
  funext z
  have hh := h c (1-P) ((MvPolynomial.totalDegree_sub _ _).trans (by simpa using hP))
    (fun x hx => ha x (by intro he; simp [booleanEval] at he; simp [booleanEval,he] at hx)) z
  apply (show ∀ x : K, 1 - x ≠ 0 → x = 0 by decide) _
  simpa [booleanEval] using hh

/-- The two components of the local check space. -/
abbrev Check (m r : ℕ) := ↥(V (Pair m) (r-1)) × ↥(V (Pair m) r)

def col (g : RG m) (r : ℕ) (z : Point m) : Module.Dual K (Check m r) where
  toFun t := (if Bad g false z then t.1.val z else 0) +
    (if left z = right z then 0 else t.2.val z)
  map_add' a b := by
    split_ifs <;> simp
    abel
  map_smul' c a := by
    split_ifs <;> simp [mul_add]

theorem hits (h : Rich g r) {f : Func (Pair m)} (hf : f ∈ V (Pair m) r)
    (c : Bool) (hz : ∀ w, ¬Bad g c w → f w = 0) : f = 0 := by
  by_contra hn
  obtain ⟨w,hw,hc⟩ := h f hf hn c
  exact hw (hz w hc)

/-- Lowering the test degree by one makes either hitting set survive
a single erasure. -/
theorem erasure (h : Rich g r) (hr : 1 ≤ r) {f : Func (Pair m)}
    (hf : f ∈ V (Pair m) (r-1)) (z : Point m) (c : Bool)
    (hz : ∀ w, w ≠ z → ¬Bad g c w → f w = 0) : f = 0 := by
  have ho (w : Point m) (hw : w ≠ z) : f w = 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    let L := coord i - coord i z • (1 : Func (Pair m))
    have hL : L ∈ V (Pair m) 1 := Submodule.sub_mem _ (Parity.coord_V _)
      (smul_mem _ _ (Parity.one_V _ _))
    have hl : L w ≠ 0 := by
      cases hw' : w i <;> cases hz' : z i <;> simp [L,coord,hw',hz'] at hi ⊢
    have he : f * L = 0 := by
      refine hits h (Parity.V_mono _ (by omega) (Parity.mul_V hf hL)) c ?_
      intro x hx
      by_cases e : x = z
      · simp [e,L]
      simp [hz x e hx]
    exact (mul_eq_zero.mp (show f w * L w = 0 from congrFun he w)).resolve_right hl
  have he : Bad g false z ∨ Bad g true z := by
    cases e : edge g (left z) (right z) <;> simp [Bad,e]
  rcases he with he|he
  · exact hits h (Parity.V_mono _ (Nat.sub_le _ _) hf) false fun w hw =>
      ho w fun e => hw (e.symm ▸ he)
  exact hits h (Parity.V_mono _ (Nat.sub_le _ _) hf) true fun w hw =>
    ho w fun e => hw (e.symm ▸ he)

theorem deletion (h : Rich g r) (hr : 1 ≤ r) (z : Point m) (t : Check m r)
    (ht : ∀ w, w ≠ z → col g r w t = 0) : col g r z t = 0 := by
  let a := t.1.val
  let b := t.2.val
  have h0 (w) (hw : w ≠ z) (hc : ¬Bad g false w) : b w = 0 := by
    have hn : left w ≠ right w := fun e => hc (.inl e)
    simpa [col,hc,hn,b] using ht w hw
  have h1 (w) (hw : w ≠ z) (hc : ¬Bad g true w) : a w + b w = 0 := by
    have hn : left w ≠ right w := fun e => hc (.inl e)
    have hb : Bad g false w := .inr (fun e => hc (.inr (by simp [e])))
    simpa [col,hb,hn,a,b] using ht w hw
  have ha : a = 0 := by
    by_cases hz : Bad g false z
    · have hb : b = 0 := hits h t.2.property false fun w hw => h0 w (fun e => hw (e.symm ▸ hz)) hw
      exact erasure h hr t.1.property z true fun w hw hc => by simpa [hb] using h1 w hw hc
    have he : Bad g true z := .inr fun e => hz (.inr (by simp [e]))
    have hab : a + b = 0 := hits h (Submodule.add_mem _ (Parity.V_mono _ (Nat.sub_le _ _) t.1.property)
      t.2.property) true fun w hw => h1 w (fun e => hw (e.symm ▸ he)) hw
    exact erasure h hr t.1.property z false fun w hw hc => by
      simpa [h0 w hw hc] using congrFun hab w
  have hb : b = 0 := by
    by_cases hz : Bad g false z
    · exact hits h t.2.property false fun w hw => h0 w (fun e => hw (e.symm ▸ hz)) hw
    have he : Bad g true z := .inr fun e => hz (.inr (by simp [e]))
    exact hits h t.2.property true fun w hw => by
      simpa [ha] using h1 w (fun e => hw (e.symm ▸ he)) hw
  change (if Bad g false z then a z else 0) + (if left z = right z then 0 else b z) = 0
  simp [ha,hb]

theorem no_coloop (h : Rich g r) (hr : 1 ≤ r) (z : Point m) :
    col g r z ∈ span K (col g r '' {w | w ≠ z}) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let _ : FiniteDimensional K (Check m r) := inferInstance
  rw [← Module.apply_evalEquiv_symm_apply K (Check m r) (col g r z) φ]
  apply deletion h hr
  intro w hw
  rw [Module.apply_evalEquiv_symm_apply]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (subset_span ⟨w,hw,rfl⟩)

end Ramsey.Near
