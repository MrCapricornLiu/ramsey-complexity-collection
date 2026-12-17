module
public import Ramsey.Signed.Model
public import Ramsey.Signed.Tensor

/-! # Disjoint pairs and independent coordinate choices -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r : ℕ}

def Touch (i : Fin r) (e : Edge r) : Prop := i = e.1 ∨ i = e.2

def center (M : Finset (Edge r)) := (M.image Prod.fst) ∪ (M.image Prod.snd)

def Packing (M : Finset (Edge r)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ i, Touch i e → ¬Touch i f

structure Covering (M F : Finset (Edge r)) : Prop where
  sub : M ⊆ F
  pack : Packing M
  cover : ∀ e ∈ F, e.1 ∈ center M ∨ e.2 ∈ center M

theorem mem_center {M : Finset (Edge r)} {i : Fin r} :
    i ∈ center M ↔ ∃ e ∈ M, Touch i e := by
  simp only [center, mem_union, mem_image, Touch]
  grind

theorem center_card (M : Finset (Edge r)) : (center M).card ≤ 2*M.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem exists_cover (F : Finset (Edge r)) : ∃ M, Covering M F := by
  let A := F.powerset.filter Packing
  have h₀ : A.Nonempty := ⟨∅,by simp [A,Packing]⟩
  obtain ⟨M,hM,hm⟩ := exists_max_image A Finset.card h₀
  obtain ⟨hs,hp⟩ := mem_filter.mp hM
  have hsub := mem_powerset.mp hs
  refine ⟨M,hsub,hp,?_⟩
  intro e he
  by_contra! hn
  have hd (i : Fin r) (hi : Touch i e) : i ∉ center M := by
    rcases hi with rfl|rfl
    · exact hn.1
    · exact hn.2
  have he' : e ∉ M := fun h => hn.1 (mem_center.mpr ⟨e,h, Or.inl rfl⟩)
  have hp' : Packing (insert e M) := by
    intro a ha b hb hneq i hi hj
    rcases mem_insert.mp ha with rfl|has <;> rcases mem_insert.mp hb with rfl|hbs
    · exact hneq rfl
    · exact hd i hi (mem_center.mpr ⟨b,hbs,hj⟩)
    · exact hd i hj (mem_center.mpr ⟨a,has,hi⟩)
    · exact hp _ has _ hbs hneq i hi hj
  have hle := hm (insert e M) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he hsub), hp'⟩)
  rw [card_insert_of_notMem he'] at hle
  omega

def chosen (F : Finset (Edge r)) := Classical.choose (exists_cover F)

theorem chosen_cover (F : Finset (Edge r)) : Covering (chosen F) F :=
  Classical.choose_spec (exists_cover F)

theorem Covering.nonempty {M F : Finset (Edge r)} (hm : Covering M F)
    (hf : F.Nonempty) : M.Nonempty := by
  obtain ⟨e,he⟩ := hf
  rcases hm.cover e he with hi|hi <;>
    obtain ⟨f,hf,_⟩ := mem_center.mp hi <;> exact ⟨f,hf⟩

end

section
variable {r n : ℕ}

def putPair (e : Edge r) (X : Side r n) (p : Pair n) : Side r n :=
  update (update X e.1 p.1) e.2 p.2

theorem avg_pair [NeZero n] (e : Edge r) (f : Side r n → ℝ) :
    (𝔼 X, f X) = 𝔼 X, 𝔼 p, f (putPair e X p) := by
  rw [avg_update e.2, avg_update e.1 (fun X => 𝔼 y, f (update X e.2 y))]
  refine expect_congr rfl fun X _ => ?_
  rw [← univ_product_univ, expect_product]
  rfl

theorem v_put_same (e : Edge r) (he : e ∈ edges r) (X : Side r n) (p : Pair n) :
    valPair e (putPair e X p) = p := by
  simp [valPair,putPair,update_of_ne ((mem_edges _).mp he).ne]

theorem v_put_other (e k : Edge r) (hd : ∀ i, Touch i k → ¬Touch i e)
    (X : Side r n) (p : Pair n) : valPair k (putPair e X p) = valPair k X := by
  have hs (i : Fin r) (hi : Touch i k) : putPair e X p i = X i := by
    have hl : i ≠ e.1 := fun eq => hd i hi (Or.inl eq)
    have hr : i ≠ e.2 := fun eq => hd i hi (Or.inr eq)
    rw [putPair,update_of_ne hr,update_of_ne hl]
  exact Prod.ext (hs _ (Or.inl rfl)) (hs _ (Or.inr rfl))

theorem packing_avg [NeZero n] (M : Finset (Edge r)) (hm : Packing M) (hs : M ⊆ edges r)
    (f : Edge r → Pair n → ℝ) :
    (𝔼 X, ∏ e ∈ M, f e (valPair e X)) = ∏ e ∈ M, 𝔼 p, f e p := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert e M he ih =>
    have hm' : Packing M := fun a ha b hb => hm a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    have hs' : M ⊆ edges r := (subset_insert _ _).trans hs
    have he' := hs (mem_insert_self e M)
    rw [prod_insert he, ← ih hm' hs', mul_expect, avg_pair e]
    refine expect_congr rfl fun X _ => ?_
    rw [expect_mul]
    refine expect_congr rfl fun p _ => ?_
    rw [prod_insert he, v_put_same _ he']
    congr 1
    refine prod_congr rfl fun k hk => ?_
    have hne : k ≠ e := fun eq => he (eq ▸ hk)
    rw [v_put_other e k (hm k (mem_insert_of_mem hk) e (mem_insert_self e M) hne)]

theorem packing_keys [NeZero n] (M : Finset (Edge r)) (hm : Packing M) (hs : M ⊆ edges r) :
    SplitKeys (fun e : M => fun X : Side r n => valPair e X) := by
  intro g
  let f : Edge r → Pair n → ℝ := fun e => if h : e ∈ M then g ⟨e,h⟩ else fun _ => 1
  have he := packing_avg M hm hs f
  have h₁ (X : Side r n) : (∏ e ∈ M, f e (valPair e X)) = ∏ e : M, g e (valPair e X) := by
    rw [prod_subtype M (p := fun e => e ∈ M) (fun _ => Iff.rfl)]
    exact prod_congr rfl fun e _ => by simp [f,e.property]
  simp_rw [h₁] at he
  rw [he, prod_subtype M (p := fun e => e ∈ M) (fun _ => Iff.rfl)]
  exact prod_congr rfl fun e _ => by simp [f,e.property]

end


end Ramsey.Signed
