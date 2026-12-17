module
public import Ramsey.Palette.Swap
public import Ramsey.Palette.Detection

@[expose] public section

/-! # A common subcube at every clique position

All zero prefixes are the same. A nonedge between coinciding labels has
to survive the restriction, just like any other forbidden pair.
-/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

variable {g : RG m} {e : Fin b ⊕ Fin a ≃ Fin m} {σ : Vert a → Vert d}

/-- Adjacency on the subcube with all prefix bits fixed to zero. -/
def Section (e : Fin b ⊕ Fin a ≃ Fin m) (σ : Vert a → Vert d) (g : RG m) : Prop :=
  ∀ x y, (simple g).Adj (concat e (fun _ => false) x) (concat e (fun _ => false) y)
    ↔ σ x ≠ σ y

theorem section_of_exchange (h : d ≤ m) (hp : d ≤ b) (hm : b + a = m)
    (hg : simple g = reindex (exchange (columns hm) σ) (multipart h)) :
    Section (columns hm) σ g := by
  intro x y
  rw [hg]
  let p := exchange (columns hm) σ
  let v := concat (columns hm) (fun _ => false)
  change ((fun i => p (v x) (Fin.castLE h i)) ≠ (fun i => p (v y) (Fin.castLE h i))) ↔ _
  simp only [p, v, trade_zero, pad_head h hp hm]

theorem Section.collision (h : Section e σ g) {x y : Vert a}
    (hb : edge g (concat e (fun _ => false) x) (concat e (fun _ => false) y) = false) :
    σ x = σ y := by
  by_contra hn
  exact Bool.false_ne_true (hb.symm.trans ((simple_adj _ _ _).mp ((h x y).mpr hn)))

theorem forbidden {i j : Positions m} (hij : i ≠ j) {x y : Vert a} (he : σ x = σ y) :
    forbid i j x y ∈ inputs (board σ Finset.univ) F := by
  refine ⟨i,j,hij,x,y,rfl,?_⟩
  rintro w hw ⟨hi,hj⟩
  exact hij (hw.2 (by simp) (by simp) (by simpa [comp_apply,hi,hj] using he))

theorem regular_board (h : Rich σ (rm F (a/32))) (hr : 2*r ≤ 2^d+1)
    (S : Finset (Positions m)) (hs : S.card ≤ r) :
    Regular (rm F (a/32)) (board σ Finset.univ) S := by
  apply h.regular
  simp only [Finset.card_univ, Vert, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  omega

open MvPolynomial

/-- The pin substitution used here fixes no vertex identities beyond
the common prefix. -/
def fixBits (e : Fin b ⊕ Fin a ≃ Fin m) (z : Positions m × Fin m) :
    MvPolynomial (Positions m × Fin a) F :=
  pin e (fun _ => fun _ => false) (some z)

theorem fixBits_pin (e : Fin b ⊕ Fin a ≃ Fin m) :
    Blocks.SimplePin (fixBits (F := F) e) :=
  fun z => pin_leaf e (fun _ => fun _ => false) (some z)

theorem Section.inputs (h : Section e σ g) :
    ∀ q ∈ cliqueInputs (Positions m) F g, bind₁ (fixBits e) q = 0 ∨
      bind₁ (fixBits e) q ∈ Ramsey.inputs (board σ Finset.univ) F := by
  classical
  rintro _ ⟨i,j,hij,x,y,hxy,rfl⟩
  let p := fun _ : Positions m => fun _ : Fin b => false
  have htest (k : Positions m) (z : Vert m) :
      bind₁ (fixBits e) (blockIndicator (F := F) k z) =
        if pref e z = p k then blockIndicator k (suf e z) else 0 := by
    rw [← pin_test, blockIndicator, labelTest, map_prod, map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    cases z u <;> simp [fixBits,p]
  rw [forbid,map_mul,htest,htest]
  split_ifs with hx hy <;> try simp
  right
  apply forbidden hij
  apply h.collision
  change edge g (embedLabel e p i (suf e x)) (embedLabel e p j (suf e y)) = false
  rwa [embed_eq e p hx, embed_eq e p hy]

theorem Section.pc (h : Section e σ g) (hσ : Rich σ (rm F (a/32))) (hr : 3 ≤ r)
    (hc : 2*r ≤ 2^d+1) {D : ℕ} (hπ : PC (cliqueInputs (Positions m) F g) D 1) :
    r*(a/32+1) ≤ D := by
  by_contra! hd
  exact no_pc_of_regular hr hd (regular_board hσ hc)
    (pc_substitution (fixBits e) (fixBits_pin e) h.inputs hπ)

end Ramsey.Palette
