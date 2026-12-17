module
public import Ramsey.Local.Dag
public import Ramsey.Local.Result

@[expose] public section

/-! # Deleting all the equations on one pair at once

For either selector, represent the forbidden ordered pairs by a disjunction.
A single split of the two vertex blocks removes this whole disjunction.
The tests appear only in the tail of the previous line.
-/

noncomputable section
open scoped Classical BigOperators
open MvPolynomial BinaryRamsey Module
namespace Ramsey.Local

variable {F : Type} [Field F] {m d n : ℕ} {g : RG m}

/-- The falsity set of the local disjunction is the set of permitted pairs. -/
def Representation (F : Type) [Field F] (g : RG m) (d : ℕ) : Prop :=
  ∀ c : Bool, ∃ L : Line (Pair m) F, Bound d L ∧
    ∀ z, falsifies L z ↔ ¬ Bad g c z

private theorem represent (F : Type) [Field F]
    (h : ∀ c z, Bad g c z → ∃ Q : MvPolynomial (Pair m) F,
      Q.totalDegree ≤ d ∧ booleanEval Q z = 0 ∧
        ∀ w, booleanEval Q w = 0 → Bad g c w) :
    Representation F g d := by
  intro c
  let I := {z : Point m // Bad g c z}
  choose Q hd he hs using fun z : I => h c z z.property
  refine ⟨Finset.univ.image Q,?_,?_⟩
  · unfold Bound
    rw [Finset.forall_mem_image]
    exact fun i _ => hd i
  · intro z
    constructor
    · intro hf hz
      let i : I := ⟨z,hz⟩
      exact hf _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (he i)
    · intro hg p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact fun hi => hg (hs i z hi)

theorem Pieces.representation (h : Pieces g d) : Representation (ZMod 2) g d := by
  apply represent
  intro c z hz
  obtain ⟨P,hd,he,hs⟩ := h c z hz
  refine ⟨1-P,(totalDegree_sub _ _).trans (max_le (by simp) hd),?_,?_⟩
  · rw [show booleanEval (1-P) z = 1-booleanEval P z by simp [booleanEval],he,sub_self]
  · intro w hw
    rw [show booleanEval (1-P) w = 1-booleanEval P w by simp [booleanEval],
      sub_eq_zero] at hw
    exact hs w hw.symm

theorem representation_of_width (F : Type) [Field F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
    (hw : 2*m ≤ finrank (ZMod p) F * (p-1) * d) :
    Representation F g d := by
  apply represent
  intro c z hz
  obtain ⟨Q,hd,he⟩ := (single_zero_iff_prime F (p:=p) (a:=d) z).mpr
    (by simpa [Pair,two_mul] using hw)
  exact ⟨Q,hd,(he z).mpr rfl,fun w hw => (he w).mp hw ▸ hz⟩

abbrev Pairs (m : ℕ) := {z : Position m × Position m // z.1 < z.2}

private abbrev inputs (F : Type) [Field F] (g : RG m) := ramseyInputs (Positions m) F g

private def place (i : Pairs m) : Pair m → Variable m :=
  Sum.elim (fun b => some (i.val.1,b)) (fun b => some (i.val.2,b))

private def badAt (g : RG m) (i : Pairs m) (x : Assignment m) : Prop :=
  Bad g (x none) (x ∘ place i)

/-- Starting with the old proof L, append a derivation of C. The induction
allows C to include all tests on pairs already removed from U. -/
private theorem reduce {c : Bool} (hd : 1 ≤ d) (hu : Unsat (simple g))
    {T : Line (Pair m) F} (ht : Bound d T)
    (he : ∀ z, falsifies T z ↔ ¬ Bad g c z)
    (L : Prefix (inputs F g) d n) (U : Finset (Pairs m)) (C : Line (Variable m) F)
    (hC : Bound d C) (hc : ∀ x, falsifies C x → x none = c)
    (h : ∀ x, falsifies C x → ∃ i ∈ U, badAt g i x) :
    L.Append C (1 + U.card * (3*2^(2*m)-1)) := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat (fun _ => false) C := by
      by_contra! hs
      exact hu ⟨fun _ => false,hs⟩
    obtain ⟨_,⟨i,j,hij,u,v,rfl⟩,_⟩ := hv
    rw [Finset.card_empty,zero_mul,add_zero]
    refine L.push hC (.inl ⟨ramseyInput g i j u v,⟨_,_,hij.ne,_,_,rfl⟩,fun x hx => ?_⟩)
    simpa using h x hx
  | insert i U hi ih =>
    let ρ := place i
    let B := C ∪ T.image (rename ρ)
    have hb (x : Assignment m) : falsifies B x ↔ falsifies C x ∧ ¬ Bad g c (x ∘ ρ) := by
      rw [← he]
      unfold B falsifies
      rw [Finset.forall_mem_union,Finset.forall_mem_image]
      simp only [booleanEval,eval_rename,Function.comp_def]
    have hbd : Bound d B := by
      intro P hp
      rcases Finset.mem_union.mp hp with hp|hp
      · exact hC _ hp
      · obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hp
        exact (totalDegree_rename_le _ _).trans (ht p hp')
    have hu' (x) (hx : falsifies B x) : ∃ j ∈ U, badAt g j x := by
      rw [hb] at hx
      obtain ⟨j,hj,hj'⟩ := h x hx.1
      rcases Finset.mem_insert.mp hj with rfl|hj
      · unfold badAt at hj'
        rw [hc x hx.1] at hj'
        exact (hx.2 hj').elim
      · exact ⟨j,hj,hj'⟩
    obtain ⟨R,hl,hr⟩ := ih B hbd (fun x hx => hc x ((hb x).mp hx).1) hu'
    have hρ : Function.Injective ρ := by
      have hij := i.property.ne
      rintro (b|b) (e|e) <;> simp [ρ,place,hij,hij.symm]
    let V := Finset.univ.image ρ
    have hv : V.card = 2*m := by
      unfold V
      rw [Finset.card_image_of_injective _ hρ]
      simp [Pair,two_mul]
    have hW : ∀ p ∈ inputs F g, BitClause p (2*m+1) := by
      rintro _ ⟨j,k,hjk,u,v,rfl⟩
      exact ramsey_bit_clause g j k u v
    have hleaf (y : Assignment m) : ∃ p ∈ inputs F g, ∀ x, falsifies C x →
        (∀ z ∈ V, y z = x z) → falsifies B x ∨ booleanEval p x = 1 := by
      refine ⟨ramseyInput g i.val.1 i.val.2 (left (y ∘ ρ)) (right (y ∘ ρ)),
        ⟨_,_,i.property.ne,_,_,rfl⟩,fun x hx hy => ?_⟩
      have e : y ∘ ρ = x ∘ ρ := funext fun t => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      by_cases hbad : Bad g c (x ∘ ρ)
      · right
        rw [e,booleanEval_ramseyInput,hc x hx,ite_eq_left]
        exact ⟨rfl,rfl,hbad⟩
      · exact .inl ((hb x).mpr ⟨hx,hbad⟩)
    obtain ⟨t,heq,S,hs,hs'⟩ := R.split hd hW hr V hC hleaf
    rw [hv] at heq
    have he' : 1 + (insert i U).card * (3*2^(2*m)-1) =
        (1 + U.card * (3*2^(2*m)-1)) + t := by
      rw [Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul]
      omega
    rw [he']
    unfold Prefix.Append
    rw [← Nat.add_assoc]
    exact ⟨S,hl.trans hs,hs'⟩


/-- Each branch has a tautological first line. Each position pair needs
two nodes per leaf and one per internal node. -/
theorem Representation.short_exact (h : Representation F g d)
    (hd : 1 ≤ d) (hu : Unsat (simple g)) :
    Nonempty (ResPC (ramseyInputs (Positions m) F g) d
      (2 * (1 + Fintype.card (Pairs m) * (3*2^(2*m)-1)) + 1)) := by
  let G (c : Bool) : Line (Variable m) F := {if c then X none else 1-X none}
  have hg (c : Bool) (x : Assignment m) : falsifies (G c) x ↔ x none = c := by
    cases c <;> cases hx : x none <;> simp [falsifies,G,booleanEval,hx]
  have hg' (c : Bool) : Bound d (G c) := by
    intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    cases c
    · exact (totalDegree_sub _ _).trans (by simpa using hd)
    · simpa using hd
  let k := 1 + Fintype.card (Pairs m) * (3*2^(2*m)-1)
  have lift {l : ℕ} (L : Prefix (inputs F g) d l) (c : Bool) :
      L.Append (G c) k := by
    obtain ⟨T,ht,he⟩ := h c
    unfold k
    rw [← Finset.card_univ]
    refine reduce hd hu ht he L Finset.univ (G c) (hg' c) (fun x => (hg c x).mp) ?_
    intro x _
    have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat x C := by
      by_contra! hs
      exact hu ⟨x,hs⟩
    obtain ⟨_,⟨i,j,hij,u,v,rfl⟩,hc⟩ := hv
    obtain ⟨rfl,rfl,hc⟩ := (sat_clause g x i j u v).mp hc
    exact ⟨⟨(i,j),hij⟩,Finset.mem_univ _,hc⟩
  let empty : Prefix (inputs F g) d 0 := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨L,_,hl⟩ := lift empty false
  obtain ⟨R,hr,hr'⟩ := lift L true
  obtain ⟨S,_,i,hi⟩ := R.push (C:=∅) (by simp [Bound]) (.inr ⟨_,_,hr _ hl,hr',by
    intro x _
    rw [hg,hg]
    cases x none <;> simp⟩)
  change Nonempty (ResPC (inputs F g) d (2*k+1))
  rw [show 2*k+1 = 0+k+k+1 by omega]
  exact ⟨⟨S.line,S.bound,S.rule,i,by simp [hi,falsifies]⟩⟩

/-- Linear in the number of original clauses, independent of disjunction width. -/
theorem Representation.short (h : Representation F g d)
    (hd : 1 ≤ d) (hu : Unsat (simple g)) :
    ∃ n ≤ 6 * Fintype.card (ClauseIndex m) + 3,
      Nonempty (ResPC (ramseyInputs (Positions m) F g) d n) := by
  refine ⟨_,?_,h.short_exact hd hu⟩
  change 2 * (1 + Fintype.card (Pairs m) * (3*2^(2*m)-1)) + 1 ≤
    6 * Fintype.card (Pairs m × Vertex m × Vertex m) + 3
  have hv : Fintype.card (Vertex m) = 2^m := by simp [Vertex]
  rw [Fintype.card_prod,Fintype.card_prod,hv,two_mul m,pow_add]
  have hb := Nat.mul_le_mul_left (Fintype.card (Pairs m)) (Nat.sub_le (3*(2^m*2^m)) 1)
  rw [mul_left_comm (Fintype.card (Pairs m)) 3] at hb
  omega

/-- A single event gives local thresholds and short proofs at degree m + gap.
Each semantic line converts to a single product. -/
def LinearBounds (m : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  let t := gap m
  Unsat G ∧ ∀ g : RG m, simple g = G →
    NoLocal g (m-t) ∧ Pieces g (m+t) ∧
    ∃ n ≤ 6 * Fintype.card (ClauseIndex m) + 3,
      Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) (m+t) n) ∧
      ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) (m+t) n, π.used.card ≤ n

theorem linear_typical (hm : 64 ≤ m) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬∀ u : Equiv.Perm (Vert m), LinearBounds m (reindex u G))) ≤
      2 * (1/2:ℝ)^m := by
  refine le_trans ?_ (typical hm)
  apply Finset.expect_le_expect
  intro G _
  apply flag_mono
  intro hb h
  apply hb
  intro u
  obtain ⟨hu,hr⟩ := h u
  refine ⟨hu,fun g he => ?_⟩
  obtain ⟨hl,hp,_⟩ := hr g he
  obtain ⟨n,hn,⟨π⟩⟩ := hp.representation.short (by omega) (he.symm ▸ hu)
  exact ⟨hl,hp,n,hn,⟨π⟩,single_products π⟩

end Ramsey.Local
