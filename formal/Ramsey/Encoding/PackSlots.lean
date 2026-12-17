module
public import Ramsey.Encoding.Defs

@[expose] public section

/-! # Choosing subcubes for many different encodings

Each occupied slot rules out its own prefix and at most one more prefix
per physical vertex in its subcube. Avoiding both kinds of collision
lets a single permutation agree with all the encodings on the chosen
subcubes.
-/

noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Encoding

private theorem greedy {I X : Type} [Fintype I] [Fintype X] [Nonempty X] {d : ℕ}
    (R : I → X → I → X → Prop) (hs : ∀ i x j y, R i x j y → R j y i x)
    (blocked : I → I → X → Finset X) (hb : ∀ i j y, (blocked i j y).card ≤ d)
    (hg : ∀ i x j y, x ∉ blocked i j y → R i x j y)
    (hd : 0 < d) (hc : Fintype.card I * d ≤ Fintype.card X) :
    ∃ p : I → X, ∀ i j, i ≠ j → R i (p i) j (p j) := by
  have fill (U : Finset I) :
      ∃ p : I → X, ∀ i ∈ U, ∀ j ∈ U, i ≠ j → R i (p i) j (p j) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary X,by simp⟩
    | @insert i U hi ih =>
      obtain ⟨p,hp⟩ := ih
      let T := U.biUnion (fun j => blocked i j (p j))
      have ht : T.card < (univ : Finset X).card := by
        rw [card_univ]
        refine lt_of_le_of_lt (card_biUnion_le_card_mul U _ d (fun j _ => hb i j (p j))) ?_
        exact (Nat.mul_lt_mul_of_pos_right (card_lt_univ_of_notMem hi) hd).trans_le hc
      obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card ht
      let q (j) := if j = i then x else p j
      have old (j) (hj : j ∈ U) : q j = p j :=
        ite_eq_right (fun he : j = i => hi (he ▸ hj))
      have fresh (j) (hj : j ∈ U) : R i (q i) j (q j) := by
        rw [old j hj, show q i = x from ite_eq_left rfl]
        exact hg _ _ _ _ fun h => hx (mem_biUnion.mpr ⟨j,hj,h⟩)
      refine ⟨q,?_⟩
      intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl | hj'
      · exact fresh k ((mem_insert.mp hk).resolve_left hjk.symm)
      rcases mem_insert.mp hk with rfl | hk'
      · exact hs _ _ _ _ (fresh j hj')
      rw [old j hj', old k hk']
      exact hp j hj' k hk' hjk
  obtain ⟨p,hp⟩ := fill univ
  exact ⟨p,fun i j => hp i (mem_univ _) j (mem_univ _)⟩

/-- Allocate a different name prefix to every slot, and extend the chosen
values of the slot permutations to one global permutation. -/
theorem compatible_slots {m a b : ℕ} {I : Type} [Fintype I]
    (e : Fin a ⊕ Fin b ≃ Fin m) (L : I → Equiv.Perm (Vert m))
    (hc : Fintype.card I * (1 + 2^b) ≤ 2^a) :
    ∃ (v : Equiv.Perm (Vert m)) (p : I → Vert a), Injective p ∧
      ∀ i z, L i (embedLabel e p i z) = v (embedLabel e p i z) := by
  let E (x : Vert a) (z : Vert b) := embedLabel e id x z
  have he (x z) : pref e (E x z) = x := by
    funext t
    simp [E, pref, embedLabel]
  let R (i : I) (x : Vert a) (j : I) (y : Vert a) :=
    x ≠ y ∧ ∀ z t, L i (E x z) ≠ L j (E y t)
  have hs (i x j y) (h : R i x j y) : R j y i x :=
    ⟨h.1.symm,fun z t => (h.2 t z).symm⟩
  let blocked (i j : I) (y : Vert a) :=
    insert y (univ.image fun t => pref e ((L i).symm (L j (E y t))))
  have hb (i j y) : (blocked i j y).card ≤ 1 + 2^b := by
    rw [Nat.add_comm]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (by simp [Vert])) _)
  have hg (i x j y) (hx : x ∉ blocked i j y) : R i x j y := by
    refine ⟨fun h => hx (mem_insert.mpr (.inl h)),fun z t h => hx ?_⟩
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨t,mem_univ _,?_⟩))
    rw [← h, Equiv.symm_apply_apply, he]
  obtain ⟨p,hp⟩ := greedy R hs blocked hb hg (by positivity) (by simpa [Vert] using hc)
  have hpin : Injective p := fun i j h => by_contra fun h' => (hp i j h').1 h
  let f := uncurry (embedLabel e p)
  let g (u : I × Vert b) := L u.1 (f u)
  have hf : Injective f := embed_inj e p hpin
  have hgin : Injective g := by
    rintro ⟨i,z⟩ ⟨j,t⟩ h
    by_cases hij : i = j
    · subst j
      exact hf ((L i).injective h)
    · exact ((hp i j hij).2 z t h).elim
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair f g hf hgin
  exact ⟨v,p,hpin,fun i z => (hv (i,z)).symm⟩

end Ramsey.Encoding
