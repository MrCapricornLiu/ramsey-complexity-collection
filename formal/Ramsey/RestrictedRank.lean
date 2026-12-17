module
public import Ramsey.ResPC

@[expose] public section

/-! # Relative rank in the original variables over an arbitrary field

Restriction to suffix bits maps each degree layer onto the corresponding
layer of the smaller cube. This transports both ranks in the half-rank
lemma without comparing the numbers of original and free variables.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey.Blocks

variable {σ ι α β γ F : Type} [Field F] {j r : ℕ}

def original (σ F : Type) [Field F] (d : ℕ) : Submodule F ((σ → Bool) → F) where
  carrier := {f | ∃ P : MvPolynomial σ F, P.totalDegree ≤ d ∧ booleanEval P = f}
  zero_mem' := ⟨0,by simp,by ext; simp [booleanEval]⟩
  add_mem' := by
    rintro f g ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩
    exact ⟨P+Q,(totalDegree_add _ _).trans (max_le hP hQ), by ext; simp [booleanEval]⟩
  smul_mem' := by
    rintro c f ⟨P,hP,rfl⟩
    exact ⟨c • P,(totalDegree_smul_le _ _).trans hP,by ext; simp [booleanEval,smul_eq_C_mul]⟩

def project (φ : σ → MvPolynomial (ι × β) F) :
    ((σ → Bool) → F) →ₗ[F] (Cube ι β → F) where
  toFun f x := f (restricted φ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem layer_image {φ : σ → MvPolynomial (ι × β) F} (hφ : SimplePin φ)
    (hs : ∀ u, ∃ z, φ z = X u) (j : ℕ) :
    (original σ F j).map (project φ) = layer ι β F j := by
  have hdeg (z : σ) : (φ z).totalDegree ≤ 1 := by
    rcases hφ z with h | h | ⟨w,h⟩ <;> simp [h]
  apply le_antisymm
  · rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
    exact ⟨bind₁ φ P,(totalDegree_bind₁_le φ hdeg P).trans hP,
      funext fun x => (eval_pin hφ P x).symm⟩
  choose f hf using hs
  let ψ := fun u => (X (f u) : MvPolynomial σ F)
  rintro _ ⟨P,hP,rfl⟩
  refine ⟨booleanEval (bind₁ ψ P), ⟨_,(totalDegree_bind₁_le ψ (by simp [ψ]) P).trans hP,rfl⟩,?_⟩
  funext x
  change booleanEval _ (restricted φ x) = peval P x
  rw [eval_pin hφ,bind₁_bind₁]
  have he : (fun u => bind₁ φ (ψ u)) = X := by ext1 u; simp [ψ,hf]
  rw [he,bind₁_X_left]
  rfl

variable [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β]

theorem half_original (e : γ ⊕ β ≃ α) (p : ι → γ → Bool)
    (hb : 512 ≤ Fintype.card β) (hk : Fintype.card ι ≤ Fintype.card β^2)
    (hj : 2^64*j ≤ Fintype.card ι * Fintype.card β)
    {G : Family ι (β → Bool)}
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F (Fintype.card β/32)) G S) :
    let V := original (Var ι α) F j
    let L := project (pin (F:=F) e p)
    let I := idealSpace (rm F (Fintype.card β/32)) G (r-1)
    qr V (LinearMap.ker L) / 2 ≤ qr V (I.comap L) := by
  intro V L I
  have he : V.map L = layer ι β F j := by
    apply layer_image (pin_leaf e p)
    rintro ⟨i,b⟩
    exact ⟨some (i,e (.inr b)),by simp [pin]⟩
  have hr : qr (V.map L) I = qr V (I.comap L) := by
    rw [qr_eq_finrank_map_mkQ _ I,← Submodule.map_comp _ I.mkQ,
      ← qr_ker,LinearMap.ker_comp,Submodule.ker_mkQ]
  rw [qr_ker,← hr,he]
  exact half_layer hb hk hj (fun S h => hg S (h.trans (Nat.sub_le _ _)))

end Ramsey.Blocks
