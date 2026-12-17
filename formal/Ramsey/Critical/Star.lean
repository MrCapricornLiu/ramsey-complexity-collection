module
public import Ramsey.Critical.Cost

/-! # A family attaining the maximum overhead, even with affine factors

Each input has a private point. Away from the all-zero point the input
span is linear, so a cover needs at least as many tests as variables.
The positive long clause joins the last pair of tests at no extra cost.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}

namespace Star
variable {m : ℕ}

def unitBit (j : Fin m) : Func (Fin m) := failure {(j,false)}
def middle (m : ℕ) : Func (Fin m) := failure (star m none)

theorem unit_iff (j : Fin m) (x : Point (Fin m)) : unitBit j x ≠ 0 ↔ x j = true := by
  simp [unitBit,failure_iff]

theorem middle_iff (x : Point (Fin m)) : middle m x ≠ 0 ↔ ∀ j, x j = false := by
  simp [middle,star,failure_iff]

theorem unit_low (j : Fin m) (hw : 1 ≤ w) : unitBit j ∈ V (Fin m) w := by
  have hd : ∀ _ : Unit, (show Finset (Fin m × Bool) from {(j,false)}).card ≤ w :=
    fun _ => by simpa using hw
  exact small_inputs (C:=fun _ : Unit => {(j,false)}) hd _ ⟨(),rfl⟩

theorem hit (x : Point (Fin m)) : ∃ i, failure (star m i) x ≠ 0 := by
  by_cases e : ∀ j, x j = false
  · exact ⟨none,(middle_iff _).mpr e⟩
  push Not at e
  obtain ⟨j,hj⟩ := e
  exact ⟨some j,(unit_iff j _).mpr (by simpa using hj)⟩

theorem private_point (i : Option (Fin m)) :
    ∃ x : Point (Fin m), ∀ j, failure (star m j) x ≠ 0 → j = i := by
  refine ⟨fun t => decide (some t = i),?_⟩
  rintro (_|j) h
  · cases i with
    | none => rfl
    | some t => simpa using (middle_iff _).mp h t
  exact of_decide_eq_true ((unit_iff j _).mp h)

theorem core (m : ℕ) : IsLeast (Core.coreSizes (star m)) (m+1) := by
  constructor
  · refine ⟨univ,by simp,?_⟩
    push Not
    intro x
    obtain ⟨i,h⟩ := hit x
    exact ⟨i,mem_univ _,(failure_iff _ _).mp h⟩
  rintro _ ⟨U,rfl,h⟩
  push Not at h
  have hu : U = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x,hx⟩ := private_point i
    obtain ⟨j,hj,h⟩ := h x
    exact hx j ((failure_iff _ _).mpr h) ▸ hj
  simp [hu]

def bits (v : Fin m → K) : Point (Fin m) := fun i => decide (v i ≠ 0)

theorem linear {f : Func (Fin m)} (hf : f ∈ span K (Core.inputs (star m))) :
    ∃ L : (Fin m → K) →ₗ[K] K, ∀ v ≠ 0, f (bits v) = L v := by
  refine Submodule.span_induction (p:=fun g _ =>
    ∃ L : (Fin m → K) →ₗ[K] K, ∀ v ≠ 0, g (bits v) = L v) ?_
      ⟨0,fun _ _ => rfl⟩ ?_ ?_ hf
  · rintro _ ⟨(_|i),rfl⟩
    · refine ⟨0,fun v hv => ?_⟩
      change middle m (bits v) = 0
      by_contra hn
      apply hv
      funext j
      simpa [bits] using (middle_iff _).mp hn j
    refine ⟨LinearMap.proj i,fun v _ => ?_⟩
    change unitBit i (bits v) = v i
    apply (show ∀ a b : K, (a ≠ 0 ↔ b ≠ 0) → a = b by decide)
    simp [unit_iff,bits]
  · rintro f g _ _ ⟨L,hL⟩ ⟨M,hM⟩
    exact ⟨L+M,fun v hv => by simp [hL v hv,hM v hv]⟩
  · rintro a f _ ⟨L,hL⟩
    exact ⟨a • L,fun v hv => by simp [hL v hv]⟩

theorem many {T B : Finset (Func (Fin m))} (hb : (↑B : Set _) ⊆ Core.inputs (star m))
    (ht : Tests T (span K (↑B : Set (Func (Fin m))))) : m ≤ T.card := by
  choose L hL using fun f : T => linear (span_mono hb (ht.1 f.val f.property))
  let P := LinearMap.pi L
  have hi : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    obtain ⟨f,hf,hx⟩ := ht.2 (bits v)
    exact hx ((hL ⟨f,hf⟩ v hn).trans (congrFun hv ⟨f,hf⟩))
  have hc := Fintype.card_le_of_injective _ hi
  have e : (2:ℕ)^m ≤ 2^T.card := by simpa [K,ZMod.card,Fintype.card_fun] using hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e

theorem lower_bound {t : ℕ} (h : t ∈ Counts (Core.inputs (star m)) w) : m+1+m/2 ≤ t := by
  obtain ⟨_,⟨B,T,hb,ht,rfl⟩,hs⟩ := lower h
  exact (Nat.add_le_add (rank_lower (core m) hb ht)
    (Nat.div_le_div_right (many hb ht))).trans hs

def test (j i : Fin m) := if i=j then unitBit i + middle m else unitBit i

theorem tests (j : Fin m) :
    Tests (univ.image (test j)) (span K (Core.inputs (star m))) := by
  constructor
  · rintro _ hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    have h : unitBit i ∈ span K (Core.inputs (star m)) := subset_span ⟨some i,rfl⟩
    unfold test
    split
    · exact Submodule.add_mem _ h (subset_span ⟨none,rfl⟩)
    exact h
  intro x
  by_cases hx : ∀ i, x i = false
  · refine ⟨_,mem_image_of_mem (test j) (mem_univ j),?_⟩
    have hj : unitBit j x = 0 := by simpa [unit_iff,hx] using not_ne_iff.mp (by
      rw [unit_iff,hx]; decide : ¬ unitBit j x ≠ 0)
    simpa [test,hj] using (middle_iff x).mpr hx
  have h0 := not_ne_iff.mp (mt (middle_iff x).mp hx)
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  refine ⟨_,mem_image_of_mem (test j) (mem_univ i),?_⟩
  have h := (unit_iff i x).mpr (by simpa using hi)
  by_cases e : i=j <;> simp [test,e,h0] <;> simpa [e] using h

theorem small (j : Fin m) (hw : 1 ≤ w) :
    ∃ t ∈ Counts (Core.inputs (star m)) w, t ≤ m+1+m/2 := by
  let B := univ.image (failure ∘ star m)
  let T := univ.image (test j)
  have e : (↑B : Set (Func (Fin m))) = Core.inputs (star m) := by
    unfold B
    rw [coe_image,coe_univ,Set.image_univ]
    rfl
  have hp (f) (hf : f ∈ B) : Parity.IsProduct w f := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact failure_product _ hw
  have ht : Tests T (span K (↑B : Set (Func (Fin m)))) := by rw [e]; exact tests j
  have hl : ∃ g ∈ T, ∀ f ∈ T, f ≠ g → f ∈ V (Fin m) w := by
    refine ⟨_,mem_image_of_mem (test j) (mem_univ j),?_⟩
    intro f hf hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    have h : i ≠ j := fun h => hn (by rw [h])
    simpa [test,h] using unit_low i hw
  obtain ⟨t,hh,h⟩ := buy e.subset hp ht hl
  have hc : B.card ≤ m+1 := card_image_le.trans (by simp)
  have hd : T.card ≤ m := card_image_le.trans (by simp)
  exact ⟨t,hh,h.trans (by omega)⟩

end Star

theorem sharp : Sharp := by
  intro m w hw
  refine ⟨Star.core m,?_,fun _ => Star.lower_bound⟩
  have hu : ∃ t ∈ Counts (Core.inputs (star m)) w, t ≤ m+1+m/2 := by
    cases m with
    | zero =>
      refine short _ _ (star 0) _ w (Star.core 0) ?_
      rintro (_|i)
      · simp [star]
      exact Fin.elim0 i
    | succ m => exact Star.small 0 hw
  obtain ⟨t,ht,h⟩ := hu
  exact le_antisymm h (Star.lower_bound ht) ▸ ht

end Ramsey.Critical
