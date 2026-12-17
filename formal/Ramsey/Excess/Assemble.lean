module
public import Ramsey.Excess.Price
public import Ramsey.Excess.Random
public import Ramsey.Guards.Result

/-! # Scales, selection and assembly of the sharp lower bound -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open Ramsey.Signed
open Ramsey.Slice (Hom)
namespace Ramsey.Excess

open Guards
variable {r a m h o : ℕ}

lemma room₁ (hr : 2*r ≤ a) : Fintype.card (Vertex r (2^a)) ≤ 2^(2*a) := by
  rw [Fintype.card_congr ofLex, Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    two_mul a,pow_add]
  exact Nat.mul_le_mul_right _ ((show r+r ≤ a by omega).trans Nat.lt_two_pow_self.le)

lemma room₂ (hr : 2*r ≤ a) (G : SimpleGraph (Vertex r (2^a))) :
    Fintype.card (W G) ≤ 2^(4*a) := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp only [Fintype.card_prod,Fintype.card_fin]
  have hv : r ≤ 2^a := (show r ≤ a by omega).trans Nat.lt_two_pow_self.le
  grw [hv]
  rw [← pow_add,← pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by omega))

lemma wide (ha : 1 ≤ a) (hr : 2*r ≤ a) (G : SimpleGraph (Vertex r (2^a))) :
    Fintype.card (Panel G) ≤ 2^(5*a) := by
  rw [Fintype.card_sum]
  grw [room₁ hr,room₂ hr]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*a ≤ 4*a by omega)
  grw [h]
  rw [← two_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma room_core (ha : 1 ≤ a) (hr : 2*r ≤ a) (G : SimpleGraph (Vertex r (2^a)))
    (hm : 16*h ≤ m) (hh : 256*a ≤ h) (ho : o ≤ 3*m) :
    Fintype.card (CoreV G h o) ≤ 2^m := by
  rw [Fintype.card_sum, Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have he : 3*m ≤ 2^(m/2) := by
    have hx : 3*m ≤ 8*(m/2-3) := by omega
    refine hx.trans ?_
    rw [show m/2 = ((m/2)-3)+3 by omega]
    have ht : m/2 - 3 + 3 - 3 ≤ 2^(m/2 - 3) := by
      rw [Nat.add_sub_cancel]; exact Nat.lt_two_pow_self.le
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_right _ ht
  have hv := (wide ha hr G).trans (Nat.pow_le_pow_right (by decide) (show 5*a ≤ m/2 by omega))
  have hg := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3*h/4 ≤ m/2 by omega)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show m/2+2 ≤ m by omega)
  rw [pow_add,show 2^2 = (4:ℕ) by decide] at hp
  omega

lemma build (hr : 4 ≤ r) (ha : r ≤ a / 4096) (hh : 256*a ≤ h)
    (hm : 16*h ≤ m) (hscale : m ≤ 2^25 * r)
    (hdraw : (𝔼 ω : Signed.Bits r (2^a), Guards.mark (¬Hard (Signed.graph ω))) < 1/4)
    (hd : ∀ q : ℕ, q ≤ h/8 → Nonempty (Device h q)) :
    ∃ Q : SimpleGraph (Vert m), ∀ p : Equiv.Perm (Vert m), Quadratic (BinaryRamsey.reindex p Q) := by
  have h₁ : 1 ≤ a := by omega
  have h₂ : 2*r ≤ a := by omega
  obtain ⟨G,hG,hg⟩ := data_exists h₁ (room₁ h₂) hdraw
  obtain ⟨H,hH⟩ := Slice.padding (W G) (by omega : 1 ≤ 4*a) (room₂ h₂ G)
  have hh' (S b) (hs : Hom H.Adj S b) : S.card ≤ 12*a := by
    have := hH S b hs
    omega
  let q := Fintype.card (Sites r × Bool)
  have hq : q ≤ h/8 := by
    simp only [q,Sites,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,
      Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨D⟩ := hd _ hq
  obtain ⟨y,hy⟩ := exists_rows (wide h₁ h₂ G) hh
  rw [show 20*a = 8*a+12*a by omega] at hy
  let o := 3*m-(2*r+1+h)
  let e : Sites r × Bool ≃ Fin q := Fintype.equivFin _
  have htotal : 2*r+1+h+o = 3*m := by unfold o; omega
  refine pad hr hscale ?_ hG (coreGraph o H y D e) ?_ ?_ ?_ (display o H y D e)
  · simp only [Tail,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  · intro S hs
    exact lt_of_lt_of_eq ((bound_core o H y D e hy hg hh' S true hs).1 rfl) htotal
  · intro S hs
    have := (bound_core o H y D e hy hg hh' S false hs).2 rfl
    omega
  exact room_core h₁ h₂ G hm hh (by omega)

theorem assemble (htest : Signed.TestsGoal) : Goal := by
  obtain ⟨A,hA⟩ := htest.exists_forall_of_atTop
  obtain ⟨B,hB⟩ := guard.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (16*(B+256*(A+16384)))] with m hm
  let h := m/16
  let a := h/256
  let r := a/4096
  have hr : 4 ≤ r := by unfold r a h; omega
  exact build (m:=m) hr (le_refl (a/4096)) (Nat.mul_div_le h _) (Nat.mul_div_le m _)
    (by unfold r a h; omega) (hA _ (by unfold a h; omega) _ (by omega) le_rfl)
    (hB _ (by unfold h; omega))

end Ramsey.Excess
