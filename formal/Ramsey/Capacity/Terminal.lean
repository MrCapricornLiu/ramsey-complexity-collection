module
public import Ramsey.Capacity.Board

/-! # Degree costs for saving and discarding exceptional labels -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m d r K a : ℕ} {F : Type} [Field F]
namespace Board
variable (B : Board m d F)

/-- The coarse bound uses only the number of true and nominal colours. -/
theorem coarse :
    Cap B.prem Set.univ (2*2^d) (3*m + 2*2^d*price d) := by
  have h := B.eraseRare (S:=(B.E : Set (Vert m))) B.E (cap_empty _ (3*m)) le_rfl
    (fun _ h _ => h) (fun _ _ _ h _ => h)
  have t := B.eraseOrd (S:=Set.univ) (univ : Finset (Vert d)) h (by omega)
    (fun _ _ hx => ⟨hx,mem_univ _⟩)
  have e : (univ : Finset (Vert d)).card = 2^d := by simp [Vert]
  have p : (B.E.image B.hue).card ≤ 2^d := (card_le_univ _).trans (by simp [Vert])
  have := Nat.mul_le_mul_right (price d) p
  rw [e] at t
  rw [two_mul, add_mul]
  exact t.relax (by omega) (by omega)

theorem ordinaryFirst (U : Finset (Slot m d)) {T : Set (Vert m)}
    (h : Cap B.prem T a K) (hk : 3*m ≤ K) (cover : ∀ x ∈ U.toRight, x ∈ T) :
    Cap B.prem (B.room U) (a+U.toLeft.card) (K+U.toLeft.card*price d) := by
  apply B.eraseOrd U.toLeft h hk
  intro x hx hn
  rw [in_room,slot] at hx
  by_cases he : x ∈ B.E
  · rw [ite_eq_left he] at hx
    exact (hn (cover _ (mem_toRight.mpr hx))).elim
  rw [ite_eq_right he] at hx
  exact ⟨he,mem_toLeft.mpr hx⟩

/-- Save r slots inside U, first clearing the ordinary prefixes of the
selected names. At most 2r ordinary slots need clearing. -/
theorem save (U : Finset (Slot m d)) (V : Finset (Vert m))
    (hv : V ⊆ U.toRight) (hn : V.card = 2*r) (hh : (V.image B.hue).card ≤ r) :
    Cap B.prem (B.room U) (U.card-r)
      (3*m+price d+2*U.card+3*r*price d) := by
  let P := U.toLeft ∩ V.image (headBits B.ix)
  let T := (U.toLeft \ P).disjSum U.toRight
  let R := (U.toLeft \ P).disjSum (U.toRight \ V)
  have h₁ : ∀ x ∈ B.room U, x ∉ B.room T → x ∉ B.E ∧ headBits B.ix x ∈ P := by
    intro x hx ho
    rw [in_room,slot] at hx ho
    by_cases he : x ∈ B.E
    · rw [ite_eq_left he] at hx ho
      exact (ho (by simpa [T] using mem_toRight.mpr hx)).elim
    rw [ite_eq_right he] at hx ho
    refine ⟨he,by_contra fun hp => ho ?_⟩
    simpa [T] using (show headBits B.ix x ∈ U.toLeft \ P from mem_sdiff.mpr ⟨mem_toLeft.mpr hx,hp⟩)
  have h₂ : ∀ x ∈ B.room T, x ∉ B.room R → x ∈ V := by
    intro x hx ho
    rw [in_room,slot] at hx ho
    by_cases he : x ∈ B.E
    · by_contra h
      apply ho
      simp [T,he] at hx
      simp [R,he,h,hx]
    exact (ho (by simpa [R,T,he] using hx)).elim
  have h₃ : ∀ x ∈ V, ∀ y ∈ B.room T, headBits B.ix y = headBits B.ix x → y ∈ B.E := by
    intro x hx y hy h
    by_contra hn
    rw [in_room,slot,ite_eq_right hn] at hy
    simp [T] at hy
    exact hy.2 (mem_inter.mpr ⟨mem_toLeft.mpr hy.1,mem_image.mpr ⟨x,hx,h.symm⟩⟩)
  have hr := B.eraseRare V (B.slots R) (by omega) h₂ h₃
  have hs := B.eraseOrd P hr (by omega) h₁
  have hP : P.card ≤ 2*r :=
    (card_le_card (inter_subset_right (s₁:=U.toLeft) (s₂:=V.image (headBits B.ix)))).trans
      (card_image_le.trans hn.le)
  have hU : R.card + V.card + P.card = U.card := by
    rw [show R.card = (U.toLeft \ P).card + (U.toRight \ V).card from card_disjSum _ _]
    have := card_sdiff_add_card_eq_card hv
    have := card_sdiff_add_card_eq_card (show P ⊆ U.toLeft from inter_subset_left)
    have := card_toLeft_add_card_toRight (u:=U)
    omega
  have hx := Nat.mul_le_mul_right (price d) hP
  have hy := Nat.mul_le_mul_right (price d) hh
  rw [mul_assoc] at hx
  exact hs.relax (by omega) (by rw [mul_assoc 3 r]; omega)

end Board

end Ramsey.Capacity
