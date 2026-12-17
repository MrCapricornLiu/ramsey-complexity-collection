module
public import Ramsey.Palette.Compile
public import Ramsey.Palette.Halve

@[expose] public section

/-! # Moving at most two names per suffix

The default parts depend only on the first d bits. For each suffix z,
swap the all-zero prefix and the zero-padded colour of z. Unchanged
prefixes need no hypotheses on their distribution or on the colouring.
-/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

/-- The balanced complete multipartite graph in the default numbering. -/
def multipart (h : d ≤ m) : SimpleGraph (Vert m) where
  Adj x y := (fun i => x (Fin.castLE h i)) ≠ (fun i => y (Fin.castLE h i))
  symm := ⟨fun _ _ hxy => Ne.symm hxy⟩
  loopless := ⟨fun _ => not_not.mpr rfl⟩

theorem baseline (h : d ≤ m) (hc : 2^d + 1 ≤ 3*m) (hm : 2*(2^d)+d ≤ m) :
    (∃ k ≤ 2^(3*m+1) - 1, Branch.LiteralTree (multipart h) ∅ ∅ (3*m) k) ∧
    ∀ g : RG m, simple g = multipart h → ∀ (F : Type) [Field F],
      PC (cliqueInputs (Positions m) F g) (3*m) 1 := by
  have H : Branch.Search (multipart h) ∅ (fun _ => false) (3*m) :=
    Branch.prefix_search (G := multipart h) (Fin.castLE h)
      (fun _ _ he hn => hn (funext he)) hc hm _
  refine ⟨H.literalTree, fun g hg F _ => ?_⟩
  rw [← hg] at H
  exact H.pc F

theorem multipart_noClique (h : d ≤ m) (hc : 2^d < 3*m) (p : Equiv.Perm (Vert m)) :
    NoClique (reindex p (multipart h)) := by
  rintro ⟨x,hx⟩
  let f := fun j i => p (x j) (Fin.castLE h i)
  have hf : Injective f := fun _ _ he => by_contra fun hn => hx _ _ hn he
  have hs := Fintype.card_le_of_injective f hf
  simp at hs
  exact hc.not_ge hs

/-- The split uses the first b bits as a prefix and the last a as a suffix. -/
def columns (hm : b + a = m) : Fin b ⊕ Fin a ≃ Fin m :=
  finSumFinEquiv.trans (finCongr hm)

/-- Join a prefix and a suffix. -/
def concat (e : Fin b ⊕ Fin a ≃ Fin m) (u : Vert b) (v : Vert a) : Vert m :=
  fun j => Sum.elim u v (e.symm j)

theorem concat_pre (e : Fin b ⊕ Fin a ≃ Fin m) (u : Vert b) (v : Vert a) :
    pref e (concat e u v) = u := by
  ext j
  simp [concat, pref]

theorem concat_suf (e : Fin b ⊕ Fin a ≃ Fin m) (u : Vert b) (v : Vert a) :
    suf e (concat e u v) = v := by
  ext j
  simp [concat, suf]

theorem concat_eta (e : Fin b ⊕ Fin a ≃ Fin m) (x : Vert m) :
    concat e (pref e x) (suf e x) = x :=
  embed_eq e (fun _ : Unit => pref e x) (i := ()) rfl

def pad (c : Vert d) : Vert b :=
  fun j => if hj : j.val < d then c ⟨j.val,hj⟩ else false

theorem pad_head (h : d ≤ m) (hp : d ≤ b) (hm : b + a = m) (v : Vert a) (c : Vert d) :
    (fun i => concat (columns hm) (pad c) v (Fin.castLE h i)) = c := by
  funext i
  have he : Fin.castLE h i = (columns hm) (.inl (Fin.castLE hp i)) := by
    ext
    rfl
  rw [he, show concat _ _ _ _ = _ from congrFun (concat_pre (columns hm) (pad c) v)
    (Fin.castLE hp i)]
  simp [pad]

/-- Interchange at most two prefixes on each suffix fibre. -/
def trade (e : Fin b ⊕ Fin a ≃ Fin m) (σ : Vert a → Vert d) (x : Vert m) : Vert m :=
  concat e (Equiv.swap (fun _ => false) (pad (σ (suf e x))) (pref e x)) (suf e x)

theorem trade_twice (e : Fin b ⊕ Fin a ≃ Fin m) (σ : Vert a → Vert d) :
    Involutive (trade e σ) := by
  intro x
  simp [trade, concat_pre, concat_suf, concat_eta]

def exchange (e : Fin b ⊕ Fin a ≃ Fin m) (σ : Vert a → Vert d) : Equiv.Perm (Vert m) :=
  (trade_twice e σ).toPerm _

theorem trade_zero (e : Fin b ⊕ Fin a ≃ Fin m) (σ : Vert a → Vert d) (v : Vert a) :
    exchange e σ (concat e (fun _ => false) v) = concat e (pad (σ v)) v := by
  change trade _ _ _ = _
  simp [trade, concat_pre, concat_suf]

theorem support_le (e : Fin b ⊕ Fin a ≃ Fin m) (σ : Vert a → Vert d) :
    (exchange e σ).support.card ≤ 2^(a+1) := by
  let f := fun w : Bool × Vert a =>
    concat e (if w.1 then pad (σ w.2) else fun _ => false) w.2
  have hs : (exchange e σ).support ⊆ Finset.univ.image f := by
    intro x hx
    by_cases h₀ : pref e x = fun _ => false
    · exact Finset.mem_image.mpr ⟨(false,suf e x), Finset.mem_univ _, by
        simpa [f,h₀] using concat_eta e x⟩
    by_cases h₁ : pref e x = pad (σ (suf e x))
    · exact Finset.mem_image.mpr ⟨(true,suf e x), Finset.mem_univ _, by
        simpa [f,h₁] using concat_eta e x⟩
    apply False.elim
    apply Equiv.Perm.mem_support.mp hx
    change trade _ _ _ = x
    rw [trade,Equiv.swap_apply_of_ne_of_ne h₀ h₁, concat_eta]
  exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans
    (by simp [Vert, pow_succ, Nat.mul_comm])

end Ramsey.Palette
