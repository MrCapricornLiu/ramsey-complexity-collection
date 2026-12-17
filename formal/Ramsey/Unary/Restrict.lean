module
public import Ramsey.Unary.AdditionsGoal

/-! # Forgetting vertices outside the union of the lists -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary


open Function MvPolynomial
namespace Restriction

variable {ι U V F : Type} [Fintype U] [Fintype V] [Field F] {f : U → V}

def toSet (f : U → V) (R : V → V → Prop) : U → U → Prop :=
  fun x y => R (f x) (f y)

def rows (f : U → V) (A : ι → V → Prop) :=
  fun i u => A i (f u)

def pull (f : U → V) (C : Finset (Finset V)) :=
  univ.filter (fun S : Finset U => S.image f ∈ C)

omit [Fintype V] in
lemma pull_card (hf : Injective f) (C : Finset (Finset V)) :
    (pull f C).card ≤ C.card := by
  refine card_le_card_of_injOn (image f) ?_ (image_injective hf).injOn
  intro _ hs
  exact (mem_filter.mp hs).2

omit [Fintype U] [Fintype V] in
lemma live (hf : Injective f) (i : ι) (u : U) :
    killCompl (R := F) (Injective.prodMap (injective_id (α := ι)) hf) (X (i,f u)) = X (i,u) := by
  simpa using killCompl_rename_app (Injective.prodMap (injective_id (α := ι)) hf)
    (X (i,u) : MvPolynomial (ι × U) F)

omit [Fintype U] [Fintype V] in
lemma dead (hf : Injective f) (i : ι) (v : V) (h : v ∉ Set.range f) :
    killCompl (R := F) (Injective.prodMap (injective_id (α := ι)) hf) (X (i,v)) = 0 := by
  rw [killCompl, aeval_X, dite_eq_right]
  rintro ⟨⟨j,u⟩, he⟩
  exact h ⟨u,congrArg Prod.snd he⟩

lemma line (hf : Injective f) (i : ι) :
    (∑ v : V, killCompl (R := F) (Injective.prodMap (injective_id (α := ι)) hf)
      (X (i,v))) = ∑ u : U, X (i,u) := by
  rw [← sum_subset (s₁ := univ.image f) (subset_univ _) (fun v _ hv =>
    dead hf i v (by simpa using hv)), sum_image hf.injOn]
  exact sum_congr rfl (fun u _ => live hf i u)

variable {R : V → V → Prop} {A : ι → V → Prop} {C : Finset (Finset V)} {q : ℕ}

omit [Fintype U] [Fintype V] [Field F] in
lemma remains (hf : Injective f) {e : (ι × U) →₀ ℕ}
    (he : valid (toSet f R) (rows f A) e) :
    valid R A (e.mapDomain (Prod.map id f)) := by
  obtain ⟨x, hx, he⟩ := he
  have hs : (e.mapDomain (Prod.map id f)).support = e.support.image (Prod.map id f) :=
    Finsupp.mapDomain_support_of_injective (Injective.prodMap injective_id hf) _
  refine ⟨f ∘ x, ?_, ?_⟩
  · rw [hs,image_image]
    exact hx
  rw [hs]
  rintro z hz
  obtain ⟨⟨i,u⟩, hm, rfl⟩ := mem_image.mp hz
  exact congrArg f (he (i,u) hm)

omit [Fintype V] in
lemma null (R : U → U → Prop) (A : ι → U → Prop) (q : ℕ) (C : Finset (Finset U)) (i : ι) :
    Proves R A q C (0 : MvPolynomial (ι × U) F) := by
  have hh : Proves R A q C ((∑ u : U, X (i,u))-1 : MvPolynomial (ι × U) F) := .input (.row i)
  simpa using Proves.linear (0:F) 0 hh hh

lemma initial (hf : Injective f) {p : MvPolynomial (ι × V) F} (h : Initial R A p) :
    Proves (toSet f R) (rows f A) q (pull f C)
      (killCompl (Injective.prodMap (injective_id (α:=ι)) hf) p) := by
  cases h with
  | boolean z =>
    rcases z with ⟨i,v⟩
    rw [map_sub,map_pow]
    by_cases hv : v ∈ Set.range f
    · obtain ⟨u,rfl⟩ := hv
      rw [live hf]
      exact .input (.boolean _)
    rw [dead hf i v hv,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact null _ _ _ _ i
  | row i =>
    rw [map_sub,map_one,map_sum,line hf]
    exact .input (.row _)
  | @forbidden i j h u v h' =>
    rw [map_mul]
    by_cases hu : u ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hu
      by_cases hv : v ∈ Set.range f
      · obtain ⟨b,rfl⟩ := hv
        rw [live hf,live hf]
        exact .input (.forbidden h h')
      rw [dead hf j v hv,mul_zero]
      exact null _ _ _ _ j
    rw [dead hf i u hu,zero_mul]
    exact null _ _ _ _ i
  | @single i u v h =>
    rw [map_mul]
    by_cases hu : u ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hu
      by_cases hv : v ∈ Set.range f
      · obtain ⟨b,rfl⟩ := hv
        rw [live hf,live hf]
        exact .input (.single _ fun h' => h (congrArg _ h'))
      rw [dead hf i v hv,mul_zero]
      exact null _ _ _ _ i
    rw [dead hf i u hu,zero_mul]
    exact null _ _ _ _ i
  | @outside i v h =>
    by_cases hv : v ∈ Set.range f
    · obtain ⟨u,rfl⟩ := hv
      rw [live hf]
      exact .input (.outside h)
    rw [dead hf i v hv]
    exact null _ _ _ _ i

lemma transfer (hf : Injective f) {p : MvPolynomial (ι × V) F} (h : Proves R A q C p) :
    Proves (toSet f R) (rows f A) q (pull f C)
      (killCompl (Injective.prodMap (injective_id (α:=ι)) hf) p) := by
  induction h with
  | input h => exact initial hf h
  | linear a b _ _ hp ht =>
    rw [map_add,map_smul,map_smul]
    exact .linear _ _ hp ht
  | @times p z _ pay ih =>
    rcases z with ⟨i,v⟩
    rw [map_mul]
    by_cases hv : v ∈ Set.range f
    · obtain ⟨u,rfl⟩ := hv
      rw [live hf]
      apply Proves.times _ ih
      intro e he hh hq
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_killCompl] at he
      have hs : vset (e.mapDomain (Prod.map id f)) = (vset e).image f := by
        unfold vset
        rw [Finsupp.mapDomain_support_of_injective (Injective.prodMap injective_id hf),
          image_image,image_image]
        rfl
      have hp := pay _ (MvPolynomial.mem_support_iff.mpr he) (remains hf hh)
        (by rw [hs,card_image_of_injective _ hf,hq])
      exact mem_filter.mpr ⟨mem_univ _,hs ▸ hp⟩
    rw [dead hf i v hv,zero_mul]
    exact null _ _ _ _ i

lemma preserves [Fintype ι] (hf : Injective f) {s : ℝ}
    (ha : ∀ i v, A i v → v ∈ Set.range f)
    (h : ListsHard (rows f A) q s (toSet f R)) : ListsHard A q s R := by
  constructor
  · rintro ⟨x,hx⟩
    choose y hy using fun i => ha _ _ (hx.1 i (mem_univ _))
    apply h.1
    refine ⟨y,?_,?_⟩
    · intro i hi
      change A _ (f _)
      rw [hy]
      exact hx.1 _ hi
    · intro i hi j hj hn
      change R (f _) (f _)
      rw [hy,hy]
      exact hx.2 _ hi _ hj hn
  intro K _ C hp
  have hp' := transfer hf hp
  rw [map_one] at hp'
  exact (h.2 K _ hp').trans (by exact_mod_cast pull_card hf C)

end Restriction
end Ramsey.Unary
