module
public import Ramsey.Capacity.Cut

/-! # Ordinary slots, exceptional labels and terminal capacities -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

abbrev Slot (m d : ℕ) := Vert d ⊕ Vert m

/-- A list of exceptional names, a fixed nominal prefix and a proper
colouring agreeing with the prefix off the list. -/
structure Board (m d : ℕ) (F : Type) [Field F] where
  prem : Prem m F
  ix : Fin d → Fin m
  hue : Vert m → Vert d
  E : Finset (Vert m)
  small : E.card < 2^(2*d+1)
  agree : ∀ x ∉ E, hue x = headBits ix x
  bad : ∀ x y, hue x = hue y → ∀ i j : Positions m, i ≠ j → forbid i j x y ∈ prem

def price (d : ℕ) := 3*d+2

variable {m d a K : ℕ} {F : Type} [Field F]
variable {S T : Set (Vert m)} {U : Finset (Slot m d)}

namespace Board

variable (B : Board m d F)

def slot (x : Vert m) : Slot m d :=
  if x ∈ B.E then Sum.inr x else Sum.inl (headBits B.ix x)

def key : Slot m d → Vert d := Sum.elim id (headBits B.ix)

def allSlots := (univ : Finset (Vert d)).disjSum B.E

def room (V : Finset (Slot m d)) := domain B.slot V

theorem in_room {x : Vert m} : x ∈ B.room U ↔ B.slot x ∈ U := Iff.rfl

theorem key_slot (x : Vert m) : B.key (B.slot x) = headBits B.ix x := by
  by_cases h : x ∈ B.E <;> simp [slot,key,h]

theorem all_card : B.allSlots.card = 2^d + B.E.card := by
  simp [allSlots,Vert]

theorem full : B.room B.allSlots = Set.univ := by
  ext x
  by_cases h : x ∈ B.E <;> simp [in_room, slot,allSlots,h]

theorem selector (x : Vert m) :
    ∃ f : Vert m → F, Local f (price d) ∧ f x ≠ 0 ∧
      ∀ y, f y ≠ 0 → B.key (B.slot y) = B.key (B.slot x) ∧ (y ∈ B.E → y = x) := by
  have h := B.small
  have he : (insert x B.E).card < 2^(2*d+2+1) := by
    have := card_insert_le x B.E
    rw [pow_succ, pow_succ (2:ℕ) (2*d+1)]
    omega
  obtain ⟨f,hf,hx,hs,hp⟩ := local_single F B.ix B.E x he
  refine ⟨f,hf.raise (by unfold price; omega),by simp [hx],?_⟩
  intro y hy
  rw [key_slot,key_slot]
  exact ⟨hp y hy,fun h => by_contra fun he => hy (hs y h he)⟩

theorem eraseOrd (P : Finset (Vert d)) (ht : Cap B.prem T a K)
    (hk : 3*m ≤ K)
    (cov : ∀ x ∈ S, x ∉ T → x ∉ B.E ∧ headBits B.ix x ∈ P) :
    Cap B.prem S (a+P.card) (K + P.card*price d) := by
  apply hide P (fun c x => x ∉ B.E ∧ headBits B.ix x = c) ht hk
  · intro x hx hn
    obtain ⟨h,g⟩ := cov x hx hn
    exact ⟨_,g,h,rfl⟩
  rintro c _ x _ ⟨hx,ex⟩
  obtain ⟨f,hf,hfx,hs⟩ := B.selector x
  refine ⟨f,hf,hfx,?_⟩
  rintro y _ ⟨hy,ey⟩ z _ hz
  obtain ⟨ep,hs'⟩ := hs z hz
  have he : z ∉ B.E := fun h => hx (hs' h ▸ h)
  rw [key_slot,key_slot] at ep
  exact B.bad z y (by rw [B.agree z he,B.agree y hy,ep,ex,ey])

/-- Once the ordinary slots at the selected prefixes are absent, a
selected exception can be treated as a point at cost price d. -/
theorem eraseRare (V : Finset (Vert m)) (ht : Cap B.prem T a K) (hk : 3*m ≤ K)
    (cov : ∀ x ∈ S, x ∉ T → x ∈ V)
    (separated : ∀ x ∈ V, ∀ y ∈ S, headBits B.ix y = headBits B.ix x → y ∈ B.E) :
    Cap B.prem S (a+(V.image B.hue).card) (K + (V.image B.hue).card*price d) := by
  apply hide (V.image B.hue) (fun c x => x ∈ V ∧ B.hue x = c) ht hk
  · intro x hx hn
    have hv := cov x hx hn
    exact ⟨_,mem_image_of_mem _ hv,hv,rfl⟩
  rintro c _ x _ ⟨hx,ex⟩
  obtain ⟨f,hf,hfx,hs⟩ := B.selector x
  refine ⟨f,hf,hfx,?_⟩
  rintro y _ ⟨_,ey⟩ z hz hn
  obtain ⟨ep,hs'⟩ := hs z hn
  rw [key_slot,key_slot] at ep
  exact B.bad z y (by rw [hs' (separated x hx z hz ep),ex,ey])

theorem names (V : Finset (Vert m)) :
    Cap B.prem (↑V) V.card (3*m+2*V.card) := by
  apply cutCap V id id id (fun _ _ => rfl) (by omega)
  intro U _ hh
  by_cases h : U.Nonempty
  · obtain ⟨x,hx⟩ := h
    have ht : Cap B.prem (domain id U) (0+({()} : Finset Unit).card)
        (3*m+({()} : Finset Unit).card*0) := by
      apply hide {()} (fun _ _ => True) (cap_empty _ _) le_rfl
      · exact fun _ _ _ => ⟨(),by simp,trivial⟩
      intro _ _ y _ _
      refine ⟨_,Local.const 1 0,one_ne_zero,?_⟩
      intro v hv _ z hz _
      exact B.bad z v (congrArg B.hue (hh z hz v hv))
    have := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
    exact ht.relax (by rw [zero_add,card_singleton]; exact this) (by simp)
  · have he := not_nonempty_iff_eq_empty.mp h
    subst U
    exact (cap_empty B.prem _).restrict fun x hx => by simp [domain] at hx

theorem slots (U : Finset (Slot m d)) :
    Cap B.prem (B.room U) U.card (3*m+price d+2*U.card) := by
  apply cutCap U B.slot B.key B.ix (fun x _ => B.key_slot x) (by omega)
  intro V _ h
  have hc : V.toLeft.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact h _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy)
  have ho : ∀ x ∈ domain B.slot V, x ∉ (V.toRight : Set (Vert m)) →
      x ∉ B.E ∧ headBits B.ix x ∈ V.toLeft := by
    intro x hx hn
    change B.slot x ∈ V at hx
    by_cases hxe : x ∈ B.E
    · rw [slot,ite_eq_left hxe] at hx
      exact (hn (mem_toRight.mpr hx)).elim
    rw [slot,ite_eq_right hxe] at hx
    exact ⟨hxe,mem_toLeft.mpr hx⟩
  have ht := B.eraseOrd V.toLeft (B.names V.toRight) (by omega) ho
  have := card_toLeft_add_card_toRight (u:=V)
  have := Nat.mul_le_mul_right (price d) hc
  exact ht.relax (by omega) (by omega)

end Board

end Ramsey.Capacity
