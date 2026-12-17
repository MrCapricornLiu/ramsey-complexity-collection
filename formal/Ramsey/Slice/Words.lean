module
public import Ramsey.Slice.Diagonal
public import Ramsey.Grading

/-! # Functions of a short list of binary measurements -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset Submodule Module
namespace Ramsey.Slice
open Parity (K V Func)

variable {X A B J : Type} {s t r : ℕ} {a : A → X → K} {f g : X → K}

def bits (a : A → X → K) (x : X) (i : A) : Bool := decide (a i x = 1)

def words (a : A → X → K) (r : ℕ) : Submodule K (X → K) :=
  (V A r).map (LinearMap.funLeft K K (bits a))

theorem words_iff : f ∈ words a r ↔ ∃ p ∈ V A r, p ∘ bits a = f := Iff.rfl

theorem words_mono (hst : s ≤ t) (h : f ∈ words a s) : f ∈ words a t :=
  Submodule.map_mono (Parity.V_mono A hst) h

theorem word (a : A → X → K) (i : A) : a i ∈ words a 1 := by
  refine words_iff.mpr ⟨_,Parity.coord_V i,?_⟩
  funext x
  simp only [Function.comp_apply,Parity.coord,bits,decide_eq_true_eq]
  exact (show ∀ z : K, (if z = 1 then 1 else 0) = z by decide) _

theorem constant (a : A → X → K) (z : K) : (fun _ => z) ∈ words a r := by
  refine words_iff.mpr ⟨_,(V A r).smul_mem z (Parity.one_V _ _),?_⟩
  ext x
  simp

theorem multiply (hf : f ∈ words a s) (hg : g ∈ words a t) :
    f*g ∈ words a (s+t) := by
  obtain ⟨p,hp,rfl⟩ := words_iff.mp hf
  obtain ⟨q,hq,rfl⟩ := words_iff.mp hg
  exact words_iff.mpr ⟨_,Parity.mul_V hp hq,rfl⟩

theorem product (D : Finset J) {b : J → X → K} (n : J → ℕ)
    (hb : ∀ i ∈ D, b i ∈ words a (n i)) :
    ∏ i ∈ D, b i ∈ words a (∑ i ∈ D, n i) := by
  induction D using Finset.induction_on with
  | empty => rw [prod_empty]; exact constant a 1
  | insert i D hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact multiply (hb i (mem_insert_self _ _)) (ih fun j hj => hb _ (mem_insert_of_mem hj))

def sets (A : Type) [Fintype A] (s : ℕ) :=
  (univ : Finset A).powerset.filter fun D => D.card ≤ s

variable [Fintype A] [Fintype B] [Fintype J]

def pool (p : J → A → X → K) (q : J → B → X → K) (s t : ℕ) :
    Submodule K (X → K) :=
  span K (↑((univ ×ˢ (sets A s ×ˢ sets B t)).image fun k =>
    ((bitMon K k.2.1) ∘ bits (p k.1)) * ((bitMon K k.2.2) ∘ bits (q k.1))) :
    Set (X → K))

theorem rank_pool (p : J → A → X → K) (q : J → B → X → K) (s t : ℕ) :
    finrank K (pool p q s t) ≤ Fintype.card J * ((sets A s).card * (sets B t).card) := by
  unfold pool
  refine (finrank_span_finset_le_card (R:=K) _).trans (card_image_le.trans ?_)
  rw [card_product,card_product,card_univ]

theorem pool_mem {p : J → A → X → K} {q : J → B → X → K} {j : J}
    (hf : f ∈ words (p j) s) (hg : g ∈ words (q j) t) :
    f*g ∈ pool p q s t := by
  obtain ⟨a,ha,rfl⟩ := words_iff.mp hf
  obtain ⟨b,hb,rfl⟩ := words_iff.mp hg
  refine Submodule.span_induction (p:=fun u _ =>
    (u ∘ bits (p j)) * (b ∘ bits (q j)) ∈ pool p q s t) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D,hD,rfl⟩
    refine Submodule.span_induction (p:=fun v _ =>
      (bitMon K D ∘ bits (p j)) * (v ∘ bits (q j)) ∈ pool p q s t) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨E,hE,rfl⟩
      exact subset_span (mem_image.mpr ⟨(j,D,E),by simp [sets,hD,hE],rfl⟩)
    · simp
    · intro u v _ _ hu hv
      rw [Pi.add_comp,mul_add]
      exact (pool p q s t).add_mem hu hv
    · intro k v _ hv
      rw [Pi.smul_comp,mul_smul_comm]
      exact (pool p q s t).smul_mem k hv
  · simp
  · intro u v _ _ hu hv
    rw [Pi.add_comp,add_mul]
    exact (pool p q s t).add_mem hu hv
  · intro k u _ hu
    rw [Pi.smul_comp,smul_mul_assoc]
    exact (pool p q s t).smul_mem k hu

end Ramsey.Slice
