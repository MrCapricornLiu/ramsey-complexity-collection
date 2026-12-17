module
public import Ramsey.Unary.Packing
public import Ramsey.Unary.Sequence

/-! # Transferring unary proofs to ordered lists and filled graphs -/
@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Unary

section

variable {ι V F : Type} [Fintype V] [Field F] {R : V → V → Prop}
    {A : ι → V → Prop} {q : ℕ} {C : Finset (Finset V)}

/-- A unit exclusion can be multiplied at no cost for q ≥ 2. -/
private lemma times_outside (hq : 2 ≤ q) (z : ι × V) {i : ι} {v : V} (hv : ¬ A i v) :
    Proves R A q C (X z * X (i,v) : MvPolynomial (ι × V) F) := by
  refine .times z (.input (.outside hv)) fun e he _ hc => ?_
  rw [support_X, mem_singleton] at he
  simp [vset, he] at hc
  omega

/-- Filling edges incident to vertices excluded by every list preserves
a derivation with the original charged family. -/
theorem Proves.fill_outside {p : MvPolynomial (ι × V) F}
    (Z : Finset V) (hZ : ∀ i v, A i v → v ∉ Z) (hq : 2 ≤ q)
    (h : Proves R A q C p) : Proves (fill R Z) A q C p := by
  induction h with
  | input hp =>
    cases hp with
    | boolean z => exact .input (.boolean z)
    | row i => exact .input (.row i)
    | single i h => exact .input (.single i h)
    | outside h => exact .input (.outside h)
    | @forbidden i j hij u v hr =>
      by_cases hu : A i u
      · by_cases hv : A j v
        · refine .input (.forbidden hij fun hf => hr ?_)
          exact (hf.2.resolve_left (hZ i u hu)).resolve_left (hZ j v hv)
        exact times_outside hq _ hv
      rw [mul_comm]
      exact times_outside hq _ hu
  | linear a b _ _ ih it => exact .linear a b ih it
  | times z _ pay ih =>
    refine .times z ih fun e he hv hc => pay e he ?_ hc
    obtain ⟨x, hx, ha⟩ := hv
    refine ⟨x, ⟨hx.1, fun i hi j hj hij => ?_⟩, ha⟩
    have hf := hx.2 i hi j hj hij
    exact (hf.2.resolve_left (hZ i _ (hx.1 i hi))).resolve_left (hZ j _ (hx.1 j hj))

end

/-- Take k consecutive pools of a vertices in the given vertex order. -/
theorem ordered_pools {V : Type} [Fintype V] [LinearOrder V] {k a : ℕ}
    (hn : k * a ≤ Fintype.card V) :
    ∃ B : Fin k → Finset V, (∀ i, a ≤ (B i).card) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i < j → ∀ u v, u ∈ B i → v ∈ B j → u < v) := by
  let emb : Fin (k * a) ↪o V := univ.orderEmbOfCardLe (by simpa using hn)
  let f : Fin k × Fin a ↪ V := finProdFinEquiv.toEmbedding.trans emb.toEmbedding
  refine ⟨fun i => univ.image (fun r : Fin a => f (i,r)), ?_, ?_, ?_⟩
  · intro i
    have inj : Function.Injective (fun r : Fin a => f (i,r)) :=
      fun _ _ h => congrArg Prod.snd (f.injective h)
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · intro i j hij
    refine disjoint_left.mpr fun v hi hj => ?_
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    obtain ⟨s, _, hs⟩ := mem_image.mp hj
    exact hij (congrArg Prod.fst (f.injective hs.symm))
  · intro i j hij u v hu hv
    obtain ⟨r, _, rfl⟩ := mem_image.mp hu
    obtain ⟨s, _, rfl⟩ := mem_image.mp hv
    apply emb.strictMono
    change r.val + a * i.val < s.val + a * j.val
    have h := Nat.mul_le_mul_left a (show i.val + 1 ≤ j.val from hij)
    rw [Nat.mul_succ] at h
    omega

end Ramsey.Unary
