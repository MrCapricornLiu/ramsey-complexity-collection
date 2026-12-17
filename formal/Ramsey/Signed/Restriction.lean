module
public import Ramsey.Signed.PatternCount

/-! # Extending partial cliques and restricting vector tests -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n κ : ℕ} {ω : Bits r n}
   {A B : Finset (Fin r)} {X Y : Side r n}

theorem selected_all (r : ℕ) :
    selected (univ : Finset (Fin r)) univ = univ := by
  ext ⟨b,i⟩
  cases b <;> simp

theorem side_left_iff (ω : Bits r n) (X : Side r n) :
    SideOK ω false univ X ↔ XOK ω X := by simp [SideOK,XOK,node_left]

theorem side_right_iff (ω : Bits r n) (Y : Side r n) :
    SideOK ω true univ Y ↔ YOK ω Y := by simp [SideOK,YOK,node_right]

theorem across_iff (ω : Bits r n) (A B : Finset (Fin r)) (X Y : Side r n) :
    CrossOK ω A B ∅ X Y ↔ ∀ e ∈ A ×ˢ B, Present ω X Y e := by
  simp [CrossOK]
  exact ⟨fun h i j hi hj => h i hi j hj,fun h i hi j hj => h i j hi hj⟩

theorem cross_iff (ω : Bits r n) (A B : Finset (Fin r)) (E : Finset (Edge r))
    (X Y : Side r n) :
    CrossOK ω A B E X Y ↔ ∀ e ∈ A ×ˢ B, (Present ω X Y e ↔ e ∉ E) := by
  simp [CrossOK]
  exact ⟨fun h i j hi hj => h i hi j hj,fun h i hi j hj => h i j hi hj⟩

theorem Neighbor.complete_sides [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    (hx : SideOK ω false A X) (hy : SideOK ω true B Y) :
    ∃ X' Y' : Side r n, XOK ω X' ∧ YOK ω Y' ∧
      (∀ i ∈ A, X' i = X i) ∧ (∀ j ∈ B, Y' j = Y j) ∧
      (∀ e ∉ A ×ˢ B, Present ω X' Y' e) := by
  let E := (A ×ˢ B).filter fun e => ¬ Present ω X Y e
  have hp : Pattern ω A B E X Y := by
    refine ⟨hx,hy,(cross_iff _ _ _ _ _ _).mpr ?_⟩
    intro e he
    simp [E,he]
  have hf := (fits_iff _ _ _ _ _ _).mpr hp
  obtain ⟨V,hv,ha⟩ := nbr.complete s hf
  let X' := fun i => V (false,i)
  let Y' := fun j => V (true,j)
  have hv' : combine X' Y' = V := by
    ext ⟨b,i⟩; cases b <;> rfl
  rw [← selected_all r, ← hv', fits_iff] at hv
  refine ⟨X',Y',(side_left_iff _ _).mp hv.1,(side_right_iff _ _).mp hv.2.1,
    fun _ hi => ha _ (selected_false.mpr hi),fun _ hj => ha _ (selected_true.mpr hj),?_⟩
  rintro ⟨i,j⟩ hn
  exact (hv.2.2 i (mem_univ _) j (mem_univ _)).mpr
    (fun he => hn (mem_filter.mp he).1)

end

section
variable {r n κ d : ℕ} {ω : Bits r n} {T : Tables r n d}
    {A B : Finset (Fin r)} {X Y : Side r n}

def assigned (T : Tables r n d) (X Y : Side r n) (e : Edge r) : Dual d :=
  T e.1 e.2 (X e.1) (Y e.2)

theorem Tests.zero (ht : Tests (graph ω) d T) {e : Edge r}
    (he : Present ω X Y e) : assigned T X Y e = 0 := ht.1 _ _ _ _ he

theorem Tests.restrict [NeZero n] (ht : Tests (graph ω) d T) (nbr : Neighbor ω κ)
    (s : Scale r n κ) (hx : SideOK ω false A X) (hy : SideOK ω true B Y) :
    (∑ e ∈ A ×ˢ B, assigned T X Y e) = 0 ↔ CrossOK ω A B ∅ X Y := by
  rw [across_iff]
  constructor
  · intro hz
    obtain ⟨X',Y',hx',hy',ha,hb,he⟩ := nbr.complete_sides s hx hy
    have hz' : (∑ e : Edge r, assigned T X' Y' e) = 0 := by
      rw [← sum_subset (subset_univ (A ×ˢ B)) (fun e _ hn => ht.zero (he _ hn))]
      apply Eq.trans _ hz
      refine sum_congr rfl fun e hm => ?_
      rw [assigned,assigned,ha _ (mem_product.mp hm).1,hb _ (mem_product.mp hm).2]
    rw [Fintype.sum_prod_type] at hz'
    have hc := (tester_iff ht hx' hy').mp hz'
    intro e hm
    have hh := hc e.1 e.2
    rw [ha _ (mem_product.mp hm).1,hb _ (mem_product.mp hm).2] at hh
    exact hh
  · exact fun h => sum_eq_zero fun _ he => ht.zero (h _ he)

def focus (A B : Finset (Fin r)) (E : Finset (Edge r)) : Finset (Edge r) :=
  (A ×ˢ B) ∩ E

theorem focus_sub (A B : Finset (Fin r)) (E : Finset (Edge r)) :
    focus A B E ⊆ A ×ˢ B := inter_subset_left

theorem Tests.focus_eq (ht : Tests (graph ω) d T)
    {E : Finset (Edge r)} (hp : Pattern ω A B E X Y) :
    (∑ e ∈ focus A B E, assigned T X Y e) = ∑ e ∈ A ×ˢ B, assigned T X Y e := by
  apply sum_subset (focus_sub A B E)
  intro e he hn
  have hm : e ∉ E := fun h => hn (mem_inter.mpr ⟨he,h⟩)
  exact ht.zero (((cross_iff _ _ _ _ _ _).mp hp.2.2 e he).mpr hm)

end


end Ramsey.Signed
