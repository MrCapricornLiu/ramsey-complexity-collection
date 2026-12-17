module
public import Ramsey.Capacity.Pairing
public import Ramsey.Capacity.Balance

/-! # One step of pair-preserving recursive capacity reduction -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m d H k n q r : ℕ} {α β γ F : Type} [Field F]

theorem Thin.precomp [DecidableEq α] [DecidableEq γ] {T : Finset α} {J : Finset β}
    {t : α → γ} (h : Thin T t H) (v : β → α)
    (hv : ∀ x ∈ J, v x ∈ T) (hi : Set.InjOn v (J : Set β)) : Thin J (t ∘ v) H := by
  intro a
  have he := card_image_of_injOn (hi.mono (coe_subset.mpr
    (filter_subset (fun x => (t ∘ v) x = a) J)))
  rw [← he]
  refine (card_le_card ?_).trans (h a)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hj,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hv x hj,ht⟩

namespace Board

variable {B : Board m d F} {T : Finset (Slot m d)}

def HasPairs (B : Board m d F) (T : Finset (Slot m d)) (r : ℕ) : Prop :=
  ∃ J, Pairing B.hue T.toRight J ∧ J.card = r

theorem HasPairs.bound (h : B.HasPairs T r) : 2*r ≤ T.card := by
  obtain ⟨J,hj,nj⟩ := h
  obtain ⟨V,hv,nv,_⟩ := hj.extract nj.ge
  have := card_le_card hv
  have := card_toLeft_add_card_toRight (u:=T)
  omega

theorem HasPairs.branch (h : B.HasPairs T r) (u : Slot m d → Vert n) (ix : Fin n → Fin m)
    (hx : ∀ x, B.slot x ∈ T → u (B.slot x) = headBits ix x)
    (hu : Thin T u H) (hk : T.card ≤ 2^k * H)
    (hr : 0 < r) (hb : 45*H ≤ T.card) (hq : 4*q ≤ r) (hs : 45*r*H ≤ (r-4*q)^2) :
    ∃ f : Slot m d → Bool, Test B.prem B.slot T f k ∧
      ∀ z : Bool, let U := T.filter fun x => f x = z
                  3*U.card ≤ 2*T.card ∧ B.HasPairs U q := by
  have hT := h.bound
  obtain ⟨J,hj,nj⟩ := h
  subst r
  obtain ⟨t,_,ht,tt⟩ := atoms B.prem T u ix hx hu hk
  let l (x : Vert m × Vert m) : Slot m d := Sum.inr x.1
  let w (x : Vert m × Vert m) : Slot m d := Sum.inr x.2
  have hl := ht.precomp l (J:=J) (fun _ he => mem_toRight.mp (hj.left _ he))
    (fun _ ha _ hb he => hj.fst ha hb (Sum.inr.inj he))
  have hw := ht.precomp w (J:=J) (fun _ he => mem_toRight.mp (hj.right _ he))
    (fun _ ha _ hb he => hj.snd ha hb (Sum.inr.inj he))
  obtain ⟨ω,hw'⟩ := Moments.split T J t (t ∘ l) (t ∘ w) (by omega) hr ht hl hw hb hq hs
  refine ⟨ω ∘ t,tt ω,?_⟩
  intro z
  obtain ⟨hwz,hz⟩ := hw' z
  obtain ⟨K,hk,nk⟩ := exists_subset_card_eq hz
  have j : Pairing B.hue T.toRight K := hj.sub (hk.trans (filter_subset _ _))
  exact ⟨hwz,K,⟨fun e he => mem_toRight.mpr (mem_filter.mpr
    ⟨mem_toRight.mp (j.left _ he),(mem_filter.mp (hk he)).2.1⟩),
    fun e he => mem_toRight.mpr (mem_filter.mpr
    ⟨mem_toRight.mp (j.right _ he),(mem_filter.mp (hk he)).2.2⟩),
    j.agree,j.fst,j.snd,j.apart⟩,nk⟩

end Board

end Ramsey.Capacity
