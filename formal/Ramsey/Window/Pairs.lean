module
public import Ramsey.Window.Challenge
public import Ramsey.Window.Weights
public import Ramsey.Channel.Random

/-! # The symmetric code on unordered pairs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Local (left right)
open Channel (Code Growth supp mem_supp)

variable {m r : ℕ}

abbrev name (u : Vert m) := Fintype.equivFin (Vert m) u

abbrev Ix (m : ℕ) := {p : Vert m × Vert m // name p.1 < name p.2}

theorem diff (i : Ix m) : i.val.1 ≠ i.val.2 :=
  fun h => ne_of_lt i.property (congrArg name h)

def pt (u v : Vert m) : Point m := Sum.elim u v

@[simp] theorem left_pt (u v : Vert m) : left (pt u v) = u := rfl
@[simp] theorem right_pt (u v : Vert m) : right (pt u v) = v := rfl

@[simp] theorem pt_lr (z : Point m) : pt (left z) (right z) = z := by
  funext i; cases i <;> rfl

def rev (z : Point m) : Point m := z ∘ Sum.swap

@[simp] theorem rev_rev (z : Point m) : rev (rev z) = z := by
  funext i; cases i <;> rfl

@[simp] theorem rev_pt (u v : Vert m) : rev (pt u v) = pt v u := by
  funext i; cases i <;> rfl

def arg (p : Ix m) := pt p.val.1 p.val.2

def symmetric (m r : ℕ) : Code (Point m) where
  carrier := {f | f ∈ V (Pair m) r ∧ ∀ z, f (rev z) = f z}
  zero_mem' := ⟨zero_mem _,fun _ => rfl⟩
  add_mem' := fun a b => ⟨add_mem a.1 b.1,fun z => by simp [a.2 z,b.2 z]⟩
  smul_mem' := fun c _ a => ⟨smul_mem _ c a.1,fun z => by simp [a.2 z]⟩

def cut (m : ℕ) : (Point m → K) →ₗ[K] (Ix m → K) where
  toFun f := f ∘ arg
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def S (m r : ℕ) : Code (Ix m) := (symmetric m r).map (cut m)

theorem card_vert (m : ℕ) : Fintype.card (Vert m) = 2^m := by
  simp [Vert]

theorem card_pair (m : ℕ) : Fintype.card (Pair m) = 2*m := by
  simp [Pair,two_mul]

theorem card_pt (m : ℕ) : Fintype.card (Point m) = 2^(2*m) := by
  rw [Fintype.card_fun,Fintype.card_bool,card_pair]

theorem two_sides {T : Finset (Point m)} {U : Finset (Ix m)}
    (h : ∀ i, arg i ∈ T ∨ rev (arg i) ∈ T → i ∈ U) :
    T.card ≤ 2^m + 2*U.card := by
  let D := (univ : Finset (Vert m)).image (fun u => pt u u)
  let A := U.image arg
  let B := U.image (fun i => rev (arg i))
  have ht : T ⊆ D ∪ (A ∪ B) := by
    intro z hz
    let u := left z
    let v := right z
    have he : pt u v = z := pt_lr z
    rcases lt_trichotomy (name u) (name v) with h₁|h₁|h₁
    · let i : Ix m := ⟨(u,v),h₁⟩
      have hi : i ∈ U := h i (.inl (he.symm ▸ hz : pt u v ∈ T))
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i,hi,he⟩))
    · have : u = v := (Fintype.equivFin _).injective h₁
      exact mem_union_left _ (mem_image.mpr ⟨u,mem_univ _,by simpa only [this] using he⟩)
    · let i : Ix m := ⟨(v,u),h₁⟩
      have e : rev (arg i) = z := (rev_pt v u).trans he
      have hi : i ∈ U := h i (.inr (e.symm ▸ hz : rev (arg i) ∈ T))
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,hi,e⟩))
  rw [two_mul]
  exact (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (by rw [card_univ,card_vert])) ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))))

theorem ix_bounds (m : ℕ) : 2^(2*m) ≤ 2^m + 2*Fintype.card (Ix m) ∧
    Fintype.card (Ix m) ≤ 2^(2*m) := by
  constructor
  · simpa only [card_univ,card_pt] using
      two_sides (T:=univ) (U:=(univ : Finset (Ix m))) (fun i _ => mem_univ _)
  · exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod,card_vert,
      two_mul,pow_add])

theorem wt_le {f : Point m → K} (hf : f ∈ symmetric m r) :
    wt f ≤ 2^m + 2*wt (cut m f) := by
  apply two_sides
  intro i hi
  simp only [mem_filter,mem_univ,true_and,hf.2,or_self] at hi
  exact mem_filter.mpr ⟨mem_univ i,hi⟩

theorem lower {f : Point m → K} (hf : f ∈ symmetric m r) (hne : f ≠ 0) :
    2^(2*m-r) ≤ wt f := by
  have := rm_distance hf.1 hne
  rwa [card_pair,Fintype.card_subtype] at this

theorem min_weight {D : ℕ} (h : 2^m + 2*D ≤ 2^(2*m-r)) :
    Channel.Distance (S m r) D := by
  intro z hz hn
  obtain ⟨f,hf,hfz⟩ := (Submodule.mem_map.mp hz)
  subst z
  have he : f ≠ 0 := by rintro rfl; exact hn (map_zero _)
  have := h.trans ((lower hf he).trans (wt_le hf))
  exact Nat.cast_le.mpr (show D ≤ wt (cut m f) by omega)

theorem light_le (b : ℕ) :
    (light (S m r) b).ncard ≤ (light (V (Pair m) r) (2*b+2^m)).ncard := by
  refine le_trans ?_ (Set.ncard_image_le (f:=cut m))
  refine Set.ncard_le_ncard ?_
  rintro z ⟨⟨f,hf,rfl⟩,hz⟩
  exact ⟨f,⟨hf.1,by have := wt_le hf; omega⟩,rfl⟩

theorem cut_inj {f : Point m → K} (ht : 2^m < 2^(2*m-r))
    (hf : f ∈ symmetric m r) (hz : cut m f = 0) : f = 0 := by
  by_contra hn
  have hw := wt_le hf
  have he : wt (cut m f) = 0 := by simp [wt,hz]
  exact ht.not_ge ((lower hf hn).trans (by omega))

theorem growth_cut {J d : ℝ} (ht : 2*2^m ≤ 2^(2*m-r))
    (h : Growth (V (Pair m) r) J d) : Growth (S m r) J (d/4) := by
  intro U hu hj
  let T := symmetric m r ⊓ U.comap (cut m)
  have hsub : T ≤ V (Pair m) r := fun _ hz => hz.1.1
  have hm : T.map (cut m) = U := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f,hf,rfl⟩
      exact hf.2
    intro z hz
    obtain ⟨f,hf,rfl⟩ := hu hz
    exact ⟨f,⟨hf,hz⟩,rfl⟩
  have hr : finrank K U = finrank K T := by
    rw [← hm,← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (cut_inj (by have : 0 < 2^m := (by positivity); omega)
      f.property.1 hf)
  have hs : (supp T).card ≤ 2^m + 2*(supp U).card := by
    apply two_sides
    intro i hi
    rw [mem_supp]
    simp only [mem_supp,Channel.active] at hi
    rcases hi with ⟨f,hf,he⟩ | ⟨f,hf,he⟩
    · exact ⟨cut m f,hf.2,he⟩
    · exact ⟨cut m f,hf.2,by rwa [hf.1.2] at he⟩
  rw [hr] at hj ⊢
  by_cases hn : ∀ f ∈ T, f = 0
  · have he : T = ⊥ := (Submodule.eq_bot_iff _).mpr hn
    rw [he]
    simp
  push Not at hn
  obtain ⟨f,hf,hn⟩ := hn
  have hb : wt f ≤ (supp T).card :=
    card_le_card fun i hi => mem_supp.mpr ⟨f,hf,(mem_filter.mp hi).2⟩
  have ha := ht.trans ((lower hf.1 hn).trans hb)
  have hc : ((supp T).card:ℝ) ≤ 4*(supp U).card := by exact_mod_cast (show
    (supp T).card ≤ 4*(supp U).card by omega)
  linarith [h T hsub hj]

end Ramsey.Window
