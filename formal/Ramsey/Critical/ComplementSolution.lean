module
public import Ramsey.Critical.Complement
public import Ramsey.Critical.Price

/-! # Complementary inputs isolate the role of factor degree -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical.Complement
open Parity (K Func Point Space ProductProof V IsProduct one_V)

variable {σ : Type} {f : Func σ} {s w n : ℕ}

theorem inputs_cover (f : Func σ) (x : Point σ) : ∃ g ∈ inputs f, g x ≠ 0 := by
  by_cases hz : f x = 0
  · exact ⟨1-f,by simp [inputs],by simp [hz]⟩
  exact ⟨f,by simp [inputs],hz⟩

theorem both {B : Finset (Func σ)} (h0 : f ≠ 0) (h1 : f ≠ 1)
    (hb : (↑B : Set (Func σ)) ⊆ inputs f) (ht : ∀ x, ∃ g ∈ B, g x ≠ 0) :
    f ∈ B ∧ 1-f ∈ B := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h0
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h1
  obtain ⟨g,hg,hgx⟩ := ht x
  obtain ⟨q,hq,hqy⟩ := ht y
  have e : f x = 1 := (show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hx
  have d : f y = 0 := (show ∀ a : K, a ≠ 1 → a = 0 by decide) _ hy
  constructor
  · rcases (show g = f ∨ g = 1-f from hb hg) with rfl|rfl
    · exact hg
    simp [e] at hgx
  rcases (show q = f ∨ q = 1-f from hb hq) with rfl|rfl
  · exact (hqy d).elim
  exact hq

variable [Fintype σ]

theorem four (h0 : f ≠ 0) (h1 : f ≠ 1) {D : Space σ} (h : f ∈ D) (ho : (1 : Func σ) ∈ D) :
    2 ≤ finrank K D ∧
    (finrank K D ≤ 2 → ∀ g ∈ D, g = 0 ∨ g = 1 ∨ g = f ∨ g = 1-f) := by
  let R : Finset (Func σ) := {0,1,f,1-f}
  have hf : f ≠ 1-f := by
    intro e
    have := congrFun e (fun _ => false)
    exact (show ∀ a : K, a ≠ 1-a by decide) _ this
  have hr : R.card = 4 := by
    have hn : (1 : Func σ) ≠ 1-f := by
      intro eq
      exact h0 (sub_eq_self.mp eq.symm)
    unfold R
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,zero_ne_one,
      h0.symm,(sub_ne_zero.mpr h1.symm).symm,false_or,not_false_eq_true]),
      card_insert_of_notMem (by simp [h1.symm,hn]),
      card_insert_of_notMem (by simpa only [mem_singleton] using hf),card_singleton]
  have hs : R ⊆ (D : Set (Func σ)).toFinset := by
    intro g hg
    rw [Set.mem_toFinset]
    simp only [R,mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact D.zero_mem
    · exact ho
    · exact h
    · exact D.sub_mem ho h
  have hd : (D : Set (Func σ)).toFinset.card = 2 ^ finrank K D := by
    rw [Set.toFinset_card]
    change Fintype.card ↥D = _
    rw [Module.card_eq_pow_finrank (K:=K),ZMod.card]
  have hl := card_le_card hs
  rw [hr,hd] at hl
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl,?_⟩
  intro hu g hg
  have he : R = (D : Set (Func σ)).toFinset := eq_of_subset_of_card_le hs
    (by rw [hr,hd]; exact Nat.pow_le_pow_right (by decide) hu)
  have := (show g ∈ R by rw [he,Set.mem_toFinset]; exact hg)
  simpa only [R,mem_insert,mem_singleton] using this


omit [Fintype σ] in
theorem both_mem {B : Finset (Func σ)} (hf : f ∈ B) (hg : 1-f ∈ B) :
    f ∈ span K (↑B : Set (Func σ)) ∧ (1 : Func σ) ∈ span K (↑B : Set (Func σ)) := by
  have h : f ∈ span K (↑B : Set (Func σ)) := subset_span hf
  have e : f + (1-f) = 1 := by abel
  exact ⟨h, e ▸ (span K (↑B : Set (Func σ))).add_mem h (subset_span hg)⟩

theorem static_price (h0 : f ≠ 0) (h1 : f ≠ 1) : IsLeast (Prices (inputs f)) 2 := by
  constructor
  · let B : Finset (Func σ) := {f,1-f}
    obtain ⟨h,ho⟩ := both_mem (f:=f) (B:=B) (by simp [B]) (by simp [B])
    have hl := (four h0 h1 h ho).1
    have hu : finrank K (span K (↑B : Set (Func σ))) ≤ B.card :=
      finrank_span_finset_le_card (R:=K) B
    have hc : B.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    refine ⟨B,{1},by simp [B,inputs],⟨?_,?_⟩,?_⟩
    · simpa using ho
    · exact fun x => ⟨1,by simp,one_ne_zero⟩
    simp only [card_singleton]
    omega
  rintro _ ⟨B,T,hb,ht,rfl⟩
  obtain ⟨hf,hg⟩ := both h0 h1 hb (covered ht)
  obtain ⟨h,ho⟩ := both_mem hf hg
  exact (four h0 h1 h ho).1.trans (Nat.le_add_right _ _)

theorem realize {B : Finset (Func σ)}
    (ho : (1 : Func σ) ∈ span K (↑B : Set (Func σ))) (h : f ∈ span K (↑B : Set (Func σ)))
    (hp : ∀ g ∈ B, IsProduct w g) : ∃ t ∈ Counts (inputs f) w, t ≤ B.card := by
  have he : f + (1-f) = 1 := by abel
  have hd : Der (inputs f) (span K (↑B : Set (Func σ))) (f + (1-f)) :=
    Der.add (.input (by simp [inputs]) h)
      (.input (by simp [inputs]) ((span K (↑B : Set (Func σ))).sub_mem ho h))
  rw [he] at hd
  exact hd.to_counts hp

theorem necessary (h0 : f ≠ 0) (h1 : f ≠ 1) (ht : 2 ∈ Counts (inputs f) w) :
    IsProduct w f ∨ IsProduct w (1-f) := by
  obtain ⟨m,π,hc⟩ := ht
  obtain ⟨i,hi⟩ := π.root
  let j : Fin m := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  let D := span K (π.used : Set (Func σ))
  have ho : (1 : Func σ) ∈ D := Extract.in_dictionary π (subset_span (.inr ⟨i,i.isLt,hi⟩))
  have h : f ∈ D := by
    have hd : π.line j ∈ D := Extract.in_dictionary π (subset_span (.inr ⟨j,j.isLt,rfl⟩))
    rcases π.rule j with ha|⟨k,_,hk,_⟩
    · rcases (show π.line j = f ∨ π.line j = 1-f from (raw_iff _).mp ha) with he|he
      · rwa [he] at hd
      rw [he] at hd
      simpa using D.sub_mem ho hd
    exact (Nat.not_lt_zero k (Fin.lt_def.mp hk)).elim
  have hd := (four h0 h1 h ho).2 ((finrank_span_finset_le_card π.used).trans_eq hc)
  have hne : ∃ g ∈ π.used, g ≠ 1 := by
    by_contra! he
    have hs : π.used ⊆ {1} := fun g hg => mem_singleton.mpr (he g hg)
    have := card_le_card hs
    rw [hc,card_singleton] at this
    omega
  obtain ⟨g,hg,hn⟩ := hne
  obtain ⟨hz,l,k,rfl⟩ := (π.mem_used g).mp hg
  have hp := π.product l k
  rcases hd _ (subset_span hg) with h|h|h|h
  · contradiction
  · contradiction
  · exact .inl (h ▸ hp)
  exact .inr (h ▸ hp)

theorem sufficient (h0 : f ≠ 0) (h1 : f ≠ 1) (hp : IsProduct w f ∨ IsProduct w (1-f)) :
    IsLeast (Counts (inputs f) w) 2 := by
  have hl : ∀ t ∈ Counts (inputs f) w, 2 ≤ t := by
    intro t ht
    obtain ⟨s,hs,hst⟩ := lower ht
    exact ((static_price h0 h1).2 hs).trans hst
  obtain ⟨g,hg,hp⟩ : ∃ g, (g = f ∨ g = 1-f) ∧ IsProduct w g :=
    hp.elim (fun h => ⟨_,.inl rfl,h⟩) (fun h => ⟨_,.inr rfl,h⟩)
  let B : Finset (Func σ) := {1,g}
  let D := span K (↑B : Set (Func σ))
  have ho : (1 : Func σ) ∈ D := subset_span (by simp [B])
  have hd : g ∈ D := subset_span (by simp [B])
  have h : f ∈ D := by
    rcases hg with rfl|he
    · exact hd
    have := D.sub_mem ho hd
    rwa [he,sub_sub_cancel] at this
  obtain ⟨t,ht,hu⟩ := realize (B:=B) (w:=w) ho h (by simp [B,hp,single (one_V σ w)])
  have : B.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact ⟨(le_antisymm (hu.trans this) (hl t ht)) ▸ ht,fun {t} => hl t⟩

theorem pair_solution : PairGoal := by
  intro σ _ f h0 h1
  exact ⟨static_price h0 h1,fun _ => ⟨fun h => necessary h0 h1 h.1,sufficient h0 h1⟩⟩

open Parity (coord coord_V mul_V Flat)

omit [Fintype σ] in
theorem flat_product (hp : IsProduct 1 f) : Flat {x | f x ≠ 0} := by
  obtain ⟨ι,S,p,hp,he⟩ := hp
  obtain ⟨A,ha,eq⟩ := Parity.product_test S p hp
  have e : {x | f x ≠ 0} = {x | ∀ u ∈ A, u x = 0} := by
    rw [he,← eq]
    ext x
    simp [Parity.zeroTest]
  rw [e]
  exact Parity.flat_zeros A (fun _ h => ha h)

theorem low_formula :
    low = (1-coord 0) * (1-coord 1) + (coord 0 + coord 1) * (1-coord 2) := by
  funext x
  have h : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  simp only [low,h,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,coord]
  cases e0 : x 0 <;> cases e1 : x 1 <;> cases e2 : x 2 <;>
    simp [e0,e1,e2,filter_insert,filter_singleton]
  all_goals decide

theorem low_not_product : ¬ (IsProduct 1 low ∨ IsProduct 1 (1-low)) := by
  rintro (hp|hp)
  · have h := flat_product hp ![true,false,false] (by decide)
      ![false,true,false] (by decide) ![false,false,true] (by decide)
    exact h (by decide)
  have h := flat_product hp ![false,true,true] (by decide)
    ![true,false,true] (by decide) ![true,true,false] (by decide)
  exact h (by decide)

theorem example_solution : ExampleGoal := by
  have h0 : low ≠ 0 := fun h =>
    (show low ![false,false,false] ≠ 0 by decide) (congrFun h _)
  have h1 : low ≠ 1 := fun h =>
    (show low ![true,true,true] ≠ 1 by decide) (congrFun h _)
  obtain ⟨hs,he⟩ := pair_solution (Fin 3) low h0 h1
  have h (i : Fin 3) : 1-coord i ∈ V (Fin 3) 1 :=
    (V (Fin 3) 1).sub_mem (one_V _ _) (coord_V i)
  have h' : coord 0 + coord 1 ∈ V (Fin 3) 1 :=
    (V (Fin 3) 1).add_mem (coord_V _) (coord_V _)
  have hd : low ∈ V (Fin 3) 2 := by
    rw [low_formula]
    have ha := mul_V (h 0) (h 1)
    have hb := mul_V h' (h 2)
    exact (V (Fin 3) 2).add_mem ha hb
  refine ⟨hs,?_,(he 2).mpr (.inl (single hd))⟩
  have hl : ∀ t ∈ Counts (inputs low) 1, 2 ≤ t := by
    intro t ht
    obtain ⟨s,hs',hst⟩ := lower ht
    exact (hs.2 hs').trans hst
  have hu : ∀ t ∈ Counts (inputs low) 1, 3 ≤ t := by
    intro t ht
    by_contra! hn
    have e : t = 2 := by have := hl t ht; omega
    rw [e] at ht
    exact low_not_product ((he 1).mp ⟨ht,fun {s} => hl s⟩)
  let a : Func (Fin 3) := (1-coord 0) * (1-coord 1)
  let b : Func (Fin 3) := (coord 0 + coord 1) * (1-coord 2)
  let B : Finset (Func (Fin 3)) := {1,a,b}
  let D := span K (↑B : Set (Func (Fin 3)))
  have ho : (1 : Func (Fin 3)) ∈ D := subset_span (by simp [B])
  have hf : low ∈ D := by
    rw [low_formula]
    exact D.add_mem (show a ∈ D from subset_span (by simp [B]))
      (show b ∈ D from subset_span (by simp [B]))
  have ha : IsProduct 1 a := with_factor (single (h 0)) (h 1)
  have hb : IsProduct 1 b := with_factor (single h') (h 2)
  obtain ⟨t,ht,hc⟩ := realize (B:=B) (w:=1) ho hf (by simp [B,ha,hb,single (one_V _ _)])
  have hcard : B.card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  exact ⟨(le_antisymm (hc.trans hcard) (hu t ht)) ▸ ht,fun {t} => hu t⟩

end Ramsey.Critical.Complement
