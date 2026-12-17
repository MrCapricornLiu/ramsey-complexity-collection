module
public import Ramsey.Signed.Slices

/-! # Prescribed induced patterns and links to partial assignments -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n : ℕ}

def target (E : Finset (Edge r)) (i j : Port r) : Bool :=
  if i.1 = j.1 then true else if i.1 then decide ((j.2,i.2) ∉ E) else decide ((i.2,j.2) ∉ E)

theorem target_symm (E : Finset (Edge r)) (i j : Port r) :
    target E i j = target E j i := by
  rcases i with ⟨a,i⟩; rcases j with ⟨b,j⟩
  cases a <;> cases b <;> rfl

def Fits (ω : Bits r n) (E : Finset (Edge r)) (S : Finset (Port r)) (U : Pick r n) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    ((graph ω).Adj (node i (U i)) (node j (U j)) ↔ target E i j = true)

def selected (A B : Finset (Fin r)) := ports false A ∪ ports true B

@[simp] theorem selected_false {A B : Finset (Fin r)} {i : Fin r} :
    (false,i) ∈ selected A B ↔ i ∈ A := by simp [selected]

@[simp] theorem selected_true {A B : Finset (Fin r)} {j : Fin r} :
    (true,j) ∈ selected A B ↔ j ∈ B := by simp [selected]

theorem selected_card (A B : Finset (Fin r)) :
    (selected A B).card = A.card+B.card := by
  have hd : Disjoint (ports false A) (ports true B) := by
    rw [disjoint_left]
    rintro ⟨a,i⟩ hi hj
    simp only [mem_ports] at *
    cases a <;> simp_all
  have hi (b : Bool) : Injective (fun i : Fin r => (b,i)) := by
    intro i j h; exact congrArg Prod.snd h
  rw [selected,card_union_of_disjoint hd,ports,ports,card_image_of_injective _ (hi _),
    card_image_of_injective _ (hi _)]

def SideOK (ω : Bits r n) (b : Bool) (A : Finset (Fin r)) (X : Side r n) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
    (graph ω).Adj (node (b,i) (X i)) (node (b,j) (X j))

def Present (ω : Bits r n) (X Y : Side r n) (e : Edge r) : Prop :=
  (graph ω).Adj (left e.1 (X e.1)) (right e.2 (Y e.2))

def CrossOK (ω : Bits r n) (A B : Finset (Fin r)) (E : Finset (Edge r))
    (X Y : Side r n) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, (Present ω X Y (i,j) ↔ (i,j) ∉ E)

def Pattern (ω : Bits r n) (A B : Finset (Fin r)) (E : Finset (Edge r))
    (X Y : Side r n) : Prop :=
  SideOK ω false A X ∧ SideOK ω true B Y ∧ CrossOK ω A B E X Y

end

section
variable {r n : ℕ}

theorem fits_iff (ω : Bits r n) (A B : Finset (Fin r)) (E : Finset (Edge r))
    (X Y : Side r n) :
    Fits ω E (selected A B) (combine X Y) ↔ Pattern ω A B E X Y := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i hi j hj he
      exact (h _ (selected_false.mpr hi) _ (selected_false.mpr hj) (by simp [he])).mpr rfl
    · intro i hi j hj he
      exact (h _ (selected_true.mpr hi) _ (selected_true.mpr hj) (by simp [he])).mpr rfl
    · intro i hi j hj
      have hh := h _ (selected_false.mpr hi) _ (selected_true.mpr hj) (by simp)
      simpa only [target, Bool.false_eq_true, ↓reduceIte,decide_eq_true_eq,
        combine,node_left,node_right,Present] using hh
  · rintro ⟨hx,hy,hc⟩ ⟨a,i⟩ hi ⟨b,j⟩ hj hn
    cases a <;> cases b <;>
      simp at hi hj hn
    · exact iff_of_true (hx i hi j hj hn) rfl
    · simpa only [target, Bool.false_eq_true, ↓reduceIte,decide_eq_true_eq,
        combine,node_left,node_right,Present] using hc i hi j hj
    · rw [SimpleGraph.adj_comm,target_symm]
      simpa only [target, Bool.false_eq_true, ↓reduceIte,decide_eq_true_eq,
        combine,node_left,node_right,Present] using hc j hj i hi
    · exact iff_of_true (hy i hi j hj hn) rfl

def bothSides : (Side r n × Side r n) ≃ Pick r n where
  toFun := fun z => combine z.1 z.2
  invFun := fun U => (fun i => U (false,i),fun j => U (true,j))
  left_inv := by intro z; rfl
  right_inv := by
    intro U
    ext ⟨b,i⟩
    cases b <;> rfl

theorem avg_both (f : Pick r n → ℝ) :
    (𝔼 U, f U) = 𝔼 X, 𝔼 Y, f (combine X Y) := by
  have h := Fintype.expect_equiv bothSides (fun z => f (combine z.1 z.2)) f (fun _ => rfl)
  rw [← univ_product_univ,expect_product] at h
  exact h.symm

end

section
variable {r n κ : ℕ} {ω : Bits r n} {E : Finset (Edge r)}

theorem fits_update {i : Port r} {S : Finset (Port r)} (hi : i ∉ S)
    (U : Pick r n) (x : Fin n) :
    Fits ω E (insert i S) (update U i x) ↔ Fits ω E S U ∧ Links ω i S U (target E i) x := by
  have hne (j : Port r) (hj : j ∈ S) : j ≠ i := fun e => hi (e ▸ hj)
  have he (j : Port r) (hj : j ∈ S) :
      (ω (bitAt i j x (U j)) = target E i j) ↔
      ((graph ω).Adj (node i x) (node j (U j)) ↔ target E i j = true) := by
    rw [port_edge ω (hne j hj).symm,Bool.eq_iff_iff]
  constructor
  · intro h
    constructor
    · intro a ha b hb hn
      have ht := h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hn
      rwa [update_of_ne (hne a ha),update_of_ne (hne b hb)] at ht
    · intro j hj
      have ht := h i (mem_insert_self _ _) j (mem_insert_of_mem hj) (hne _ hj).symm
      rw [he j hj]
      rwa [update_self,update_of_ne (hne _ hj)] at ht
  · rintro ⟨hs,ht⟩ a ha b hb hn
    rcases mem_insert.mp ha with rfl|hsa <;> rcases mem_insert.mp hb with rfl|hsb
    · exact (hn rfl).elim
    · rw [update_self,update_of_ne (hne _ hsb)]
      exact (he _ hsb).mp (ht _ hsb)
    · rw [update_of_ne (hne _ hsa),update_self,SimpleGraph.adj_comm,target_symm]
      exact (he _ hsa).mp (ht _ hsa)
    · rw [update_of_ne (hne _ hsa),update_of_ne (hne _ hsb)]
      exact hs _ hsa _ hsb hn

theorem Neighbor.complete [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    {S : Finset (Port r)} {U : Pick r n} (h : Fits ω E S U) :
    ∃ V : Pick r n, Fits ω E univ V ∧ ∀ i ∈ S, V i = U i := by
  have aux (D : Finset (Port r)) : ∃ V : Pick r n,
      Fits ω E (S ∪ D) V ∧ ∀ i ∈ S, V i = U i := by
    induction D using Finset.induction_on with
    | empty => exact ⟨U,by simpa using h,fun _ _ => rfl⟩
    | insert i D _ ih =>
      obtain ⟨W,hw,hv⟩ := ih
      rw [union_insert]
      by_cases hi : i ∈ S ∪ D
      · rw [insert_eq_of_mem hi]
        exact ⟨W,hw,hv⟩
      obtain ⟨x,hx⟩ := nbr.exists_link s i _ hi W (target E i)
      refine ⟨update W i x,(fits_update hi _ _).mpr ⟨hw,hx⟩,?_⟩
      intro j hj
      have hn : j ≠ i := fun he => hi (mem_union_left _ (he ▸ hj))
      rw [update_of_ne hn,hv _ hj]
  simpa only [union_eq_right.mpr (subset_univ S)] using aux univ

end


end Ramsey.Signed
