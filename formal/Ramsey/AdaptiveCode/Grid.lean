module
public import Ramsey.AdaptiveCode.TensorGoal
public import Ramsey.AdaptiveCode.SieveGoal

/-! # Restricting grid filtrations and sum proofs -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {ι V X F : Type} [Field F] [Fintype ι]

lemma tensor_mul (f g : ι → X → F) :
    tensor f * tensor g = tensor (fun i => f i * g i) := by
  funext x
  simp [tensor,prod_mul_distrib]

lemma grid_mul {A : ι → Filtration F X} {a b : ℕ} {f g : Arr ι X F}
    (hf : f ∈ gridLevel A a) (hg : g ∈ gridLevel A b) : f*g ∈ gridLevel A (a+b) := by
  refine Submodule.span_induction (p := fun y _ => y*g ∈ gridLevel A (a+b)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨u,f,hu,hf,rfl⟩
    refine Submodule.span_induction (p := fun y _ => tensor f*y ∈ gridLevel A (a+b)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨v,g,hv,hg,rfl⟩
      exact Submodule.subset_span ⟨fun i => u i + v i,fun i => f i * g i,
        by rw [sum_add_distrib]; exact Nat.add_le_add hu hv,
        fun i => (A i).mul (hf i) (hg i),tensor_mul _ _⟩
    · simp
    · intro _ _ _ _ h h'; rw [mul_add]; exact Submodule.add_mem _ h h'
    · intro _ _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  · simp
  · intro _ _ _ _ h h'; rw [add_mul]; exact Submodule.add_mem _ h h'
  · intro _ _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

/-- The step parameter w denotes the degree allowed in an atom test. -/
def levels (A : ι → Filtration F X) (w : ℕ) : Filtration F (ι → X) where
  V j := gridLevel A (j*w)
  mono _ _ h := by
    apply Submodule.span_mono
    rintro x ⟨a,g,ha,hg,hx⟩
    exact ⟨a,g,ha.trans (Nat.mul_le_mul_right _ h),hg,hx⟩
  one := Submodule.subset_span ⟨fun _ => 0,fun _ => 1,by simp,
    fun i => (A i).one,by ext; simp [tensor]⟩
  mul {a b} {_ _} hf hg := by rw [Nat.add_mul]; exact grid_mul hf hg

omit [Fintype ι] in
def Filtration.restrict (A : Filtration F V) (P : X → V) : Filtration F X where
  V j := (A.V j).map (LinearMap.funLeft F F P)
  mono _ _ h := Submodule.map_mono (A.mono h)
  one := ⟨1,A.one,rfl⟩
  mul := by
    rintro a b _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f*g,A.mul hf hg,rfl⟩

def sliced (A : ι → Filtration F V) (P : ι → X → V) : ι → Filtration F X :=
  fun i => (A i).restrict (P i)

lemma pull_grid (A : ι → Filtration F V) (P : ι → X → V) (d : ℕ) :
    gridLevel A d ≤ (gridLevel (sliced A P) d).comap (pull F P) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,f,ha,hf,rfl⟩
  exact Submodule.subset_span ⟨a,fun i x => f i (P i x),ha,fun i => ⟨f i,hf i,rfl⟩,rfl⟩

def violation (K : Family ι V) (S : Set (ι → V)) : Prop :=
  ∃ T : Finset ι, T.card ≤ 2 ∧ ∀ x ∈ S, ¬ K.K T x

omit [Fintype ι] in
lemma atom_pull (P : ι → X → V) (A : Submodule F (Arr ι V F)) :
    pull F P (atom A) = atom (A.map (pull F P)) := by
  funext x
  change atom A (assignment P x) = _
  unfold atom
  congr 1
  exact propext ⟨by rintro h _ ⟨f,hf,rfl⟩; exact h _ hf,
    fun h f hf => h _ (Submodule.mem_map_of_mem hf)⟩

def SumDerivation.slice {w s n : ℕ} {A : ι → Filtration F V}
    {K : Family ι V} {G : Family ι X} {P : ι → X → V}
    (π : SumDerivation (levels A w) (violation K) s n) (hl : Lift K P G) :
    SumDerivation (levels (sliced A P) w) (violation G) s n where
  family i := (π.family i).map (pull F P)
  bound i := by
    rintro _ ⟨f,hf,rfl⟩
    exact pull_grid A P _ (π.bound i hf)
  line i := pull F P (π.line i)
  shape i := by
    apply Submodule.mem_comap.mp
    refine Submodule.span_le.mpr ?_ (π.shape i)
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j,(atom_pull P _).symm⟩
  rule i := by
    rcases π.rule i with ⟨T,hT,hx⟩ | ⟨j,k,hj,hk,h⟩
    · exact .inl ⟨T,hT,fun x h hG => hx _ h (hl T hT x hG)⟩
    · exact .inr ⟨j,k,hj,hk,fun x => h (assignment P x)⟩
  root := by
    obtain ⟨i,hi⟩ := π.root
    exact ⟨i,by rw [hi]; rfl⟩

end Ramsey.AdaptiveCode
