module
public import Ramsey.Guards.Independent
public import Ramsey.Guards.Schedule

/-! # Uniform interpolation in the ordered-pair graph -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

section
variable {h q : ℕ}

theorem blocks_miss (hh : 64 ≤ h) (hc : h^3 ≤ 2^(h/16)) (hq : q ≤ h/8)
    (f : Addr h → Addr q) :
    (𝔼 x : Space h → Cell h q,
      mark (∀ b, ¬∃ a, Hit f a (block hc x b))) ≤ (1/2) ^ rounds h := by
  have hp : 0 < h := by omega
  have := cells_nonempty h q hp
  let bad (y : Grid h (width h) → Cell h q) := ¬∃ a, Hit f a y
  let miss (y : Fin (rounds h) → Grid h (width h) → Cell h q) :=
    mark (∀ b, bad (y b))
  have he : (𝔼 x : Space h → Cell h q,
      mark (∀ b, ¬∃ a, Hit f a (block hc x b))) = 𝔼 y, miss y := by
    refine (avg_embedded (V := Cell h q) (slot hc)
      (fun x => miss (curry x))).trans ?_
    exact Fintype.expect_equiv (Equiv.curry _ _ _) _ _ fun _ => rfl
  rw [he]
  unfold miss
  simp_rw [mark_all]
  rw [avg_product (fun (_ : Fin (rounds h)) y => mark (bad y)),
    prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (expect_nonneg fun _ _ => mark_nonneg _)
    (grid_miss hp (width_pos h) f (width_bound hh hc hq)) _

def Missing (hc : h^3 ≤ 2^(h/16)) (x : Space h → Cell h q) : Prop :=
  ∃ A : Fin q → Addr h, ∀ b, ¬∃ a, Hit (label A) a (block hc x b)

theorem missing_bound (hh : 64 ≤ h) (hc : h^3 ≤ 2^(h/16)) (hq : q ≤ h/8) :
    (𝔼 x : Space h → Cell h q, mark (Missing hc x)) ≤ 1/4 := by
  let P (A : Fin q → Addr h) (x : Space h → Cell h q) :=
    ∀ b, ¬∃ a, Hit (label A) a (block hc x b)
  have hle := mark_union (Missing hc) P (fun _ hx => hx)
    (fun A => blocks_miss hh hc hq (label A))
  refine hle.trans ?_
  simpa [Addr,Fintype.card_fun,ZMod.card,pow_mul] using batch_bound hh hq

end

section
variable {h q : ℕ}

theorem hit_clique (hc : h^3 ≤ 2^(h/16)) (x : Space h → Cell h q)
    (A : Fin q → Addr h) (b : Fin (rounds h)) (a : Choice h (width h))
    (hhit : Hit (label A) a (block hc x b)) :
    ∃ S : Finset (Space h), S.card = h ∧ (ordered x).IsClique ↑S ∧
      ∀ i ∈ S, ∀ j : Fin q, (x i).z j = dotProduct (A j) (x i).u := by
  let t (i : Fin h) := slot hc (b,i,a i)
  have ht : StrictMono t := fun _ _ hij => slot_lt hc b hij _ _
  have he (i j : Fin h) (hij : i < j) : (ordered x).Adj (t i) (t j) :=
    (ordered_adj x (ht hij)).mpr (hhit.2 i (mem_univ _) j (mem_univ _) hij)
  refine ⟨univ.image t, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ ht.injective, card_univ, Fintype.card_fin]
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rcases lt_or_gt_of_ne (show i ≠ j from fun eq => hne (congrArg t eq)) with hij|hji
    · exact he i j hij
    · exact (he j i hji).symm
  · intro v hv j
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact congrFun (hhit.1 i (mem_univ _)) j

theorem finite_device (hh : 64 ≤ h) (hc : h^3 ≤ 2^(h/16)) (hq : q ≤ h/8) :
    Nonempty (Device h q) := by
  have := cells_nonempty h q (by omega)
  let Bad (x : Space h → Cell h q) :=
    ∃ S : Finset (Space h), (ordered x).IsIndepSet ↑S ∧ 5*h ≤ S.card
  obtain ⟨x,hm,hi⟩ : ∃ x : Space h → Cell h q, ¬ Missing hc x ∧ ¬ Bad x := by
    by_contra! hn
    have hlo : 1 ≤ 𝔼 x : Space h → Cell h q, (mark (Missing hc x) + mark (Bad x)) := by
      rw [← Fintype.expect_const (ι := Space h → Cell h q) (1:ℝ)]
      refine expect_le_expect fun x _ => ?_
      by_cases hx : Missing hc x
      · rw [mark_of hx]
        exact le_add_of_nonneg_right (mark_nonneg _)
      · rw [mark_not hx, mark_of (hn x hx), zero_add]
    rw [expect_add_distrib] at hlo
    have hb : (𝔼 x, mark (Bad x)) ≤ 1/4 := independent_bound hh
    linarith [missing_bound hh hc hq]
  refine ⟨⟨ordered x, fun i => (x i).u, fun i => (x i).z,
    ?_, ordered_basis x, ?_⟩⟩
  · intro S hs
    exact lt_of_not_ge (fun hle => hi ⟨S,hs,hle⟩)
  · intro A
    unfold Missing at hm
    push Not at hm
    obtain ⟨b,a,ha⟩ := hm A
    exact hit_clique hc x A b a ha

theorem guard : GuardGoal := by
  filter_upwards [eventual_room] with h hh
  exact fun q hq => finite_device hh.1 hh.2 hq

end


end Ramsey.Guards
