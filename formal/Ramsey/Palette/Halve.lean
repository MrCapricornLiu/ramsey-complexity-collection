module
public import Ramsey.Palette.Search

@[expose] public section

/-! # Finding a pair in one colour class by ordinary bit queries

With `d` colour coordinates left, keep exactly `2 ^ d + 1` positions that
agree on the coordinates seen so far. Query one more column, then retain
enough positions from a larger fibre. At the end only the coordinates
outside the colour set remain to be read at the two surviving positions.
-/

namespace BinaryRamsey.Branch
open Finset Function

variable {m d n : ℕ} {G : SimpleGraph (Vertex m)}

/-- Read a set of bits in any order, skipping those already fixed.
The continuation receives at least the depth left after paying for all of `T`. -/
private theorem search_batch (T : Finset (Variable m)) {S : Finset (Variable m)}
    {a : Assignment m} (hn : T.card ≤ n)
    (next : ∀ b : Assignment m, (∀ z ∈ S, b z = a z) →
      ∀ k, n ≤ k + T.card → Search G (S ∪ T) b k) : Search G S a n := by
  induction T using Finset.induction_on generalizing S a n with
  | empty =>
    simpa only [union_empty] using next a (fun _ _ => rfl) n (by simp)
  | @insert z T hz ih =>
    rw [card_insert_of_notMem hz] at hn next
    by_cases hs : z ∈ S
    · refine ih (by omega) ?_
      intro b hb k hk
      simpa only [union_insert, insert_eq_of_mem (mem_union_left T hs)] using
        next b hb k (by omega)
    cases n with
    | zero => omega
    | succ n =>
      have child (v : Bool) : Search G (insert z S) (update a z v) n := by
        refine ih (by omega) ?_
        intro b hb k hk
        rw [insert_union_comm]
        refine next b ?_ k (by omega)
        intro w hw
        have hwz : w ≠ z := fun e => hs (e ▸ hw)
        rw [hb w (mem_insert_of_mem hw), update_of_ne hwz]
      exact .split z hs (child false) (child true)

/-- The depth spent on the colour coordinates is
`(2 ^ d + 1) + ... + (2 ^ 1 + 1) = 2 * 2 ^ d + d - 2`.
Each coordinate of `U` outside `D` has already been fixed to a common value. -/
private theorem search_remaining (U : Finset (Fin m))
    (hG : ∀ x y, (∀ u ∈ U, x u = y u) → ¬G.Adj x y) (D : Finset (Fin m))
    {P : Finset (Position m)} {S : Finset (Variable m)} {a : Assignment m}
    (hP : P.card = 2 ^ D.card + 1)
    (fixed : ∀ r ∈ U, r ∉ D → ∃ v, ∀ i ∈ P, (i, r) ∈ S ∧ a (i, r) = v)
    (hn : 2 * (m - U.card) + 2 * 2 ^ D.card + D.card ≤ n + 2) : Search G S a n := by
  induction D using Finset.induction_on generalizing P S a n with
  | empty =>
    simp only [card_empty, pow_zero] at hP hn
    let T := P ×ˢ (univ \ U)
    have ht : T.card ≤ n := by
      rw [card_product, card_sdiff_of_subset (subset_univ U),
        card_univ, Fintype.card_fin, hP]
      omega
    refine search_batch T ht ?_
    intro b hb k _
    have complete (i) (hi : i ∈ P) (r) : (i, r) ∈ S ∪ T := by
      by_cases hr : r ∈ U
      · obtain ⟨_, hv⟩ := fixed r hr (notMem_empty _)
        exact mem_union_left _ (hv i hi).1
      exact mem_union_right _ (mem_product.mpr ⟨hi, mem_sdiff.mpr ⟨mem_univ _, hr⟩⟩)
    have hp : P.Nonempty := card_pos.mp (by omega)
    have hi := P.min'_mem hp
    have hj := P.max'_mem hp
    refine .leaf _ _ (P.min'_lt_max'_of_card (by omega)) (complete _ hi) (complete _ hj) ?_
    apply hG
    intro r hr
    obtain ⟨_, hv⟩ := fixed r hr (notMem_empty _)
    rw [label, label, hb _ (hv _ hi).1, hb _ (hv _ hj).1, (hv _ hi).2, (hv _ hj).2]
  | @insert r D hr ih =>
    rw [card_insert_of_notMem hr, pow_succ] at hP hn
    let T := P.image fun i => (i, r)
    have ht : T.card ≤ P.card := card_image_le
    have hpow := Nat.two_pow_pos D.card
    refine search_batch T (by omega) ?_
    intro b hb k hk
    have hsize : (univ : Finset Bool).card * 2 ^ D.card < P.card := by
      rw [card_univ, Fintype.card_bool]
      omega
    obtain ⟨v, _, hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun i => b (i, r)) (fun _ _ => mem_univ _) hsize
    obtain ⟨Q, hQ, hcard⟩ := exists_subset_card_eq hv
    refine ih (P := Q) hcard ?_ (by omega)
    intro u hu hD
    by_cases e : u = r
    · subst u
      refine ⟨v, fun i hi => ?_⟩
      obtain ⟨hip, he⟩ := mem_filter.mp (hQ hi)
      exact ⟨mem_union_right _ (mem_image_of_mem _ hip), he⟩
    obtain ⟨w, hw⟩ := fixed u hu (by simp [e, hD])
    refine ⟨w, fun i hi => ?_⟩
    obtain ⟨hs, ha⟩ := hw i (mem_filter.mp (hQ hi)).1
    exact ⟨mem_union_left _ hs, (hb _ hs).trans ha⟩

/-- A colouring by a set of coordinates gives a bit search of depth at most
`2 * (m - q) + 2 * 2 ^ q + q - 2`, where `q` is the number of coordinates. -/
theorem coordinate_search (U : Finset (Fin m))
    (hG : ∀ x y, (∀ u ∈ U, x u = y u) → ¬G.Adj x y)
    (hb : 2 ^ U.card + 1 ≤ 3 * m)
    (hn : 2 * (m - U.card) + 2 * 2 ^ U.card + U.card ≤ n + 2)
    (a : Assignment m) : Search G ∅ a n := by
  have hp : 2 ^ U.card + 1 ≤ (univ : Finset (Position m)).card := by
    simpa [Position] using hb
  obtain ⟨P, _, hP⟩ := exists_subset_card_eq hp
  exact search_remaining U hG U hP (fun _ h h' => (h' h).elim) hn

/-- Repeated indices cause no problem. Only distinct columns need to be asked. -/
theorem prefix_search (idx : Fin d → Fin m)
    (hG : ∀ x y, (∀ u, x (idx u) = y (idx u)) → ¬G.Adj x y)
    (hb : 2 ^ d + 1 ≤ 3 * m) (hs : 2 * (2 ^ d) + d ≤ m)
    (a : Assignment m) : Search G ∅ a (3 * m) := by
  let U := univ.image idx
  have hu : U.card ≤ d := card_image_le.trans (by simp)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  refine coordinate_search U ?_ (by omega) (by omega) a
  exact fun x y h => hG x y (fun u => h _ (mem_image_of_mem idx (mem_univ u)))

end BinaryRamsey.Branch
