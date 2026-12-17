module
public import Ramsey.Palette.Compile
public import Ramsey.Palette.Halve

@[expose] public section

/-! # Bit resolution after a sparse permutation of the labels

Outside an exceptional set, the colouring depends only on coordinates in
a given set U. Ask those coordinates first, partitioning the exceptional
labels at every query. Then continue down the binary trie of the surviving
candidates until the entire row is fixed or no candidate remains. Each
exceptional label pays for at most one split per coordinate outside U
across the whole row tree.
-/

noncomputable section
namespace BinaryRamsey.Branch
open Finset Function

variable {m d s : ℕ} {G : SimpleGraph (Vertex m)} {S : Finset (Variable m)}
    {a : Assignment m} {N M : ℕ}

private def FitsPath (S : Finset (Variable m)) (a b : Assignment m) : Prop :=
  ∀ z ∈ S, b z = a z

private theorem FitsPath.parent {z : Variable m} {b : Assignment m} {v : Bool}
    (hz : z ∉ S) (h : FitsPath (insert z S) (update a z v) b) : FitsPath S a b := by
  intro w hw
  have hwz : w ≠ z := fun e => hz (e ▸ hw)
  rw [h w (mem_insert_of_mem hw), update_of_ne hwz]

/-- Derive a subclause of the path mismatches with at most `N` leaves.
The number of unused variables bounds the remaining depth. -/
private def TrieBudget (G : SimpleGraph (Vertex m)) (S : Finset (Variable m))
    (a : Assignment m) (N : ℕ) : Prop :=
  ∃ k, k + 1 ≤ 2 * N ∧ ∃ C ⊆ pathClause a S, LiteralTree G S C (3 * m * m - S.card) k

private theorem TrieBudget.mono (h : TrieBudget G S a N) (h' : N ≤ M) : TrieBudget G S a M := by
  obtain ⟨k, hk, hC⟩ := h
  exact ⟨k, by omega, hC⟩

private theorem TrieBudget.leaf (i j : Position m) (hij : i < j)
    (hi : ∀ r, (i, r) ∈ S) (hj : ∀ r, (j, r) ∈ S)
    (bad : ¬G.Adj (label a i) (label a j)) : TrieBudget G S a 1 := by
  have block (p : Position m) (hp : ∀ r, (p, r) ∈ S) :
      mismatch p (label a p) ⊆ pathClause a S := by
    intro e he
    obtain ⟨r, _, rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨(p, r), hp r, rfl⟩
  exact ⟨1, le_rfl, _, union_subset (block i hi) (block j hj), .input ⟨i, j, hij, _, _, bad, rfl⟩⟩

/-- Resolving keeps both subtrees only when both contain the pivot. -/
private theorem TrieBudget.split {z : Variable m} (hz : z ∉ S)
    (hf : TrieBudget G (insert z S) (update a z false) N)
    (ht : TrieBudget G (insert z S) (update a z true) M) : TrieBudget G S a (N + M) := by
  obtain ⟨l, hl, D, hD, tD⟩ := ht
  obtain ⟨r, hr, E, hE, tE⟩ := hf
  have hcard : (insert z S).card ≤ 3 * m * m := by
    simpa [Variable, Position] using card_le_univ (insert z S)
  have hdepth : 3 * m * m - S.card = 3 * m * m - (insert z S).card + 1 := by
    rw [card_insert_of_notMem hz] at hcard ⊢
    omega
  unfold TrieBudget
  rw [hdepth]
  rw [path_insert a hz] at hD hE
  by_cases hd : ({z}, false) ∈ D
  · by_cases he : ({z}, true) ∈ E
    · have hs : D.erase ({z}, false) ∪ E.erase ({z}, true) ⊆ pathClause a S :=
        union_subset (subset_insert_iff.mp hD) (subset_insert_iff.mp hE)
      refine ⟨l + r + 1, by omega, _, hs, .resolve z hz ?_ ?_ ?_⟩
      · intro v hv
        obtain ⟨w, hw, eq⟩ := mem_image.mp (hs hv)
        have hwz : w = z := singleton_injective (congrArg Prod.fst eq)
        exact hz (hwz ▸ hw)
      · rwa [insert_erase hd]
      · rwa [insert_erase he]
    · exact ⟨r, by omega, E, (subset_insert_iff_of_notMem he).mp hE,
        tE.relax (subset_insert _ _) (Nat.le_succ _)⟩
  · exact ⟨l, by omega, D, (subset_insert_iff_of_notMem hd).mp hD,
      tD.relax (subset_insert _ _) (Nat.le_succ _)⟩

/-- Finish a pair by reading at most the bits in `T`. -/
private theorem trie_finish (T : Finset (Variable m))
    (next : ∀ b, FitsPath S a b → TrieBudget G (S ∪ T) b 1) : TrieBudget G S a (2 ^ T.card) := by
  induction T using Finset.induction_on generalizing S a with
  | empty =>
    simpa using next a (fun _ _ => rfl)
  | @insert z T hz ih =>
    rw [card_insert_of_notMem hz, pow_succ, Nat.mul_two]
    by_cases hs : z ∈ S
    · refine TrieBudget.mono (ih ?_) (Nat.le_add_right _ _)
      intro b hb
      simpa only [union_insert, insert_eq_of_mem (mem_union_left T hs)] using next b hb
    have child (v : Bool) : TrieBudget G (insert z S) (update a z v) (2 ^ T.card) := by
      refine ih ?_
      intro b hb
      rw [insert_union_comm]
      exact next b (hb.parent hs)
    exact TrieBudget.split hs (child false) (child true)

variable {C : Type}

private def candidates (r : Fin m) (L : Finset (Vertex m)) (v : Bool) :=
  L.filter fun x => x r = v

/-- `R` contains the free coordinates and `U` the colour coordinates.
`L` contains every exceptional label still possible at this node. -/
private def trieCost (R U : Finset (Fin m)) (L : Finset (Vertex m)) : ℕ :=
  2 ^ (R ∩ U).card + (R \ U).card * L.card

private theorem trieCost_split {R U : Finset (Fin m)} {r : Fin m} {L : Finset (Vertex m)}
    (hr : r ∈ R) (priority : r ∈ U ∨ (R ∩ U = ∅ ∧ L.Nonempty)) :
    trieCost (R.erase r) U (candidates r L false) +
      trieCost (R.erase r) U (candidates r L true) ≤ trieCost R U L := by
  have hc : (candidates r L false).card + (candidates r L true).card = L.card := by
    simpa only [candidates, Bool.not_eq_false] using
      card_filter_add_card_filter_not (s := L) (fun x => x r = false)
  unfold trieCost
  rw [add_add_add_comm, ← Nat.mul_add, hc, erase_inter, erase_sdiff_comm]
  rcases priority with hu | ⟨h, hL⟩
  · have he := card_erase_add_one (mem_inter.mpr ⟨hr, hu⟩)
    have he' : r ∉ R \ U := fun h => (mem_sdiff.mp h).2 hu
    rw [← he, pow_succ, Nat.mul_two, erase_eq_of_notMem he']
  · have hmem : r ∈ R \ U :=
      mem_sdiff.mpr ⟨hr, fun hu => notMem_empty _ (h ▸ mem_inter.mpr ⟨hr, hu⟩)⟩
    have := card_pos.mpr hL
    rw [h, erase_empty, card_empty, pow_zero, ← card_erase_add_one hmem, Nat.add_mul, one_mul]
    omega

private def ReadColour (U : Finset (Fin m)) (f : Vertex m → C)
    (i : Position m) (S : Finset (Variable m)) (a : Assignment m) : Prop :=
  (∀ u ∈ U, (i, u) ∈ S) ∧ ∀ b, FitsPath S a b → f (label b i) = f (label a i)

/-- Determine the colour of one row on every completion of the path.
The same leaf bound `N` for the continuation is available at every exit. -/
private theorem trie_row (U : Finset (Fin m)) (f : Vertex m → C) (E : Finset (Vertex m))
    (hU : ∀ x ∉ E, ∀ y ∉ E, (∀ u ∈ U, x u = y u) → f x = f y)
    (i : Position m) (R : Finset (Fin m)) {L : Finset (Vertex m)}
    (hR : ∀ r, r ∈ R ↔ (i, r) ∉ S)
    (hL : ∀ b, FitsPath S a b → label b i ∈ E → label b i ∈ L)
    (next : ∀ T b, S ⊆ T → (∀ c, FitsPath T b c → FitsPath S a c) →
      ReadColour U f i T b → TrieBudget G T b N) :
    TrieBudget G S a (trieCost R U L * N) := by
  induction R using Finset.strongInductionOn generalizing L S a with
  | _ R ih =>
    by_cases stop : R = ∅ ∨ (R ∩ U = ∅ ∧ L = ∅)
    · have hpos : 0 < trieCost R U L :=
        Nat.add_pos_left (Nat.two_pow_pos _) _
      have fixed (u) (hu : u ∈ U) : (i, u) ∈ S := by
        by_contra hn
        have hr := (hR u).mpr hn
        rcases stop with h | ⟨h, _⟩
        · exact notMem_empty _ (h ▸ hr)
        · exact notMem_empty _ (h ▸ mem_inter.mpr ⟨hr, hu⟩)
      refine TrieBudget.mono (next S a Subset.rfl (fun _ h => h) ⟨fixed, ?_⟩)
        (Nat.le_mul_of_pos_left N hpos)
      intro c hc
      rcases stop with h | ⟨_, he⟩
      · have eq : label c i = label a i := by
          funext r
          apply hc
          by_contra hr
          exact notMem_empty _ (h ▸ (hR r).mpr hr)
        exact congrArg f eq
      · have ordinary (b) (hb : FitsPath S a b) : label b i ∉ E :=
          fun h => notMem_empty _ (he ▸ hL b hb h)
        exact hU _ (ordinary c hc) _ (ordinary a (fun _ _ => rfl))
          (fun u hu => hc _ (fixed u hu))
    obtain ⟨r, hr, priority⟩ : ∃ r ∈ R, r ∈ U ∨ (R ∩ U = ∅ ∧ L.Nonempty) := by
      by_cases h : R ∩ U = ∅
      · obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr (fun e => stop (.inl e))
        exact ⟨r, hr, .inr ⟨h, nonempty_iff_ne_empty.mpr (fun e => stop (.inr ⟨h, e⟩))⟩⟩
      obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr h
      exact ⟨r, (mem_inter.mp hr).1, .inl (mem_inter.mp hr).2⟩
    have hz := (hR r).mp hr
    have child (v : Bool) : TrieBudget G (insert (i, r) S) (update a (i, r) v)
        (trieCost (R.erase r) U (candidates r L v) * N) := by
      refine ih _ (erase_ssubset hr) ?_ ?_ ?_
      · intro u
        simp [hR]
      · intro b hb hne
        refine mem_filter.mpr ⟨hL b (hb.parent hz) hne, ?_⟩
        exact (hb (i, r) (mem_insert_self _ _)).trans (update_self _ _ _)
      · intro T b hST hsub hcol
        exact next T b ((subset_insert _ _).trans hST) (fun c hc => (hsub c hc).parent hz) hcol
    refine TrieBudget.mono (TrieBudget.split hz (child false) (child true)) ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right N (trieCost_split hr priority)

private theorem trie_read (U : Finset (Fin m)) (f : Vertex m → C) (E : Finset (Vertex m))
    (hU : ∀ x ∉ E, ∀ y ∉ E, (∀ u ∈ U, x u = y u) → f x = f y)
    (i : Position m)
    (next : ∀ T b, S ⊆ T → (∀ c, FitsPath T b c → FitsPath S a c) →
      ReadColour U f i T b → TrieBudget G T b N) :
    TrieBudget G S a ((2 ^ U.card + (m - U.card) * E.card) * N) := by
  let R := univ.filter fun r => (i, r) ∉ S
  have hR : (R \ U).card ≤ m - U.card := by
    refine (card_le_card (sdiff_subset_sdiff_left U (subset_univ R))).trans ?_
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
  have hRU : (R ∩ U).card ≤ U.card := card_le_card inter_subset_right
  refine TrieBudget.mono (trie_row U f E hU i R (L := E) (by simp [R])
    (fun _ _ h => h) next) (Nat.mul_le_mul_right N ?_)
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) hRU) (Nat.mul_le_mul_right _ hR)

/-- Only the rows in `D` still need their colours determined. All other
rows of `P` retain their colours on every completion of the current path. -/
private theorem trie_rows [Fintype C] (U : Finset (Fin m)) (f : Vertex m → C)
    (E : Finset (Vertex m))
    (hU : ∀ x ∉ E, ∀ y ∉ E, (∀ u ∈ U, x u = y u) → f x = f y)
    (hG : ∀ x y, f x = f y → ¬G.Adj x y)
    (P : Finset (Position m)) (hP : Fintype.card C < P.card) (D : Finset (Position m))
    (known : ∀ i ∈ P, i ∉ D → ReadColour U f i S a) :
    TrieBudget G S a ((2 ^ U.card + (m - U.card) * E.card) ^ D.card *
      2 ^ (2 * (m - U.card))) := by
  induction D using Finset.induction_on generalizing S a with
  | empty =>
    rw [card_empty, pow_zero, one_mul]
    have hsize : (univ : Finset C).card < P.card := by simpa only [card_univ] using hP
    obtain ⟨i, hi, j, hj, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hsize
      (f := fun i => f (label a i)) (fun _ _ => mem_univ _)
    have finish (x y : Position m) (hx : x ∈ P) (hy : y ∈ P) (hxy : x < y)
        (heq : f (label a x) = f (label a y)) :
        TrieBudget G S a (2 ^ (2 * (m - U.card))) := by
      let T := ({x, y} : Finset (Position m)) ×ˢ (univ \ U)
      have ht : T.card = 2 * (m - U.card) := by
        rw [card_product, card_pair hxy.ne, card_sdiff_of_subset (subset_univ U),
          card_univ, Fintype.card_fin]
      have complete (i) (hi : i ∈ P) (hi' : i ∈ ({x, y} : Finset (Position m))) (r) :
          (i, r) ∈ S ∪ T := by
        by_cases hr : r ∈ U
        · exact mem_union_left _ ((known i hi (notMem_empty _)).1 r hr)
        exact mem_union_right _ (mem_product.mpr ⟨hi', mem_sdiff.mpr ⟨mem_univ _, hr⟩⟩)
      rw [← ht]
      refine trie_finish T ?_
      intro b hb
      refine TrieBudget.leaf x y hxy (complete x hx (by simp)) (complete y hy (by simp)) (hG _ _ ?_)
      have hx' := (known x hx (notMem_empty _)).2 b hb
      have hy' := (known y hy (notMem_empty _)).2 b hb
      exact hx'.trans (heq.trans hy'.symm)
    rcases lt_or_gt_of_ne hne with h | h
    · exact finish i j hi hj h he
    · exact finish j i hj hi h he.symm
  | @insert i D hi ih =>
    rw [card_insert_of_notMem hi, pow_succ', Nat.mul_assoc]
    refine trie_read U f E hU i ?_
    intro T b hST hsub hcol
    refine ih ?_
    intro j hj hD
    by_cases h : j = i
    · subst j
      exact hcol
    have hj' := known j hj (by simp [h, hD])
    refine ⟨fun u hu => hST (hj'.1 u hu), fun c hc => ?_⟩
    exact (hj'.2 c (hsub c hc)).trans (hj'.2 b (hsub b (fun _ _ => rfl))).symm

/-- Any proper colouring that depends only on the coordinates in `U` outside
an exceptional set `E` gives a regular tree. Each exceptional label contributes
at most `m - U.card` extra leaves to the query tree for one row. -/
theorem exception_tree_count [Fintype C] (U : Finset (Fin m)) (f : Vertex m → C)
    (E : Finset (Vertex m))
    (hU : ∀ x ∉ E, ∀ y ∉ E, (∀ u ∈ U, x u = y u) → f x = f y)
    (hG : ∀ x y, f x = f y → ¬G.Adj x y)
    (hm : Fintype.card C + 1 ≤ 3 * m) :
    ∃ k, k + 1 ≤ 2 * ((2 ^ U.card + (m - U.card) * E.card) ^ (Fintype.card C + 1) *
      2 ^ (2 * (m - U.card))) ∧ LiteralTree G ∅ ∅ (3 * m * m) k := by
  have hp : Fintype.card C + 1 ≤ (univ : Finset (Position m)).card := by
    simpa [Position] using hm
  obtain ⟨P, _, hP⟩ := exists_subset_card_eq hp
  obtain ⟨k, hk, B, hB, t⟩ := trie_rows U f E hU hG P (by omega) P
    (S := ∅) (a := fun _ => false) (fun _ h h' => (h' h).elim)
  have hb : B = ∅ := by simpa [pathClause] using hB
  subst B
  exact ⟨k, by simpa only [hP] using hk, by simpa using t⟩

/-- A sparse permutation increases the row leaf bound additively.
Only `2 ^ d + 1` rows need to be inspected, and two rows are completed. -/
theorem sparse_tree_count (idx : Fin d → Fin m) (p : Equiv.Perm (Vertex m))
    (hG : ∀ x y, (∀ u, p x (idx u) = p y (idx u)) → ¬G.Adj x y)
    (hm : 2 ^ d + 1 ≤ 3 * m) :
    ∃ k, k + 1 ≤ 2 * ((2 ^ d + m * p.support.card) ^ (2 ^ d + 1) * 2 ^ (2 * m)) ∧
      LiteralTree G ∅ ∅ (3 * m * m) k := by
  let U := univ.image idx
  let f : Vertex m → Fin d → Bool := fun x u => p x (idx u)
  have hU : ∀ x ∉ p.support, ∀ y ∉ p.support, (∀ u ∈ U, x u = y u) → f x = f y := by
    intro x hx y hy h
    funext u
    simp only [f, Equiv.Perm.notMem_support.mp hx, Equiv.Perm.notMem_support.mp hy]
    exact h _ (mem_image_of_mem idx (mem_univ u))
  have hc : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  obtain ⟨k, hk, t⟩ := exception_tree_count U f p.support hU
    (fun x y he => hG x y (congrFun he)) (by simpa only [hc] using hm)
  rw [hc] at hk
  have hu : U.card ≤ d := card_image_le.trans (by simp)
  have hbase : 2 ^ U.card + (m - U.card) * p.support.card ≤ 2 ^ d + m * p.support.card :=
    Nat.add_le_add (Nat.pow_le_pow_right (by decide) hu)
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  refine ⟨k, hk.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) ?_)), t⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- The support and coordinate bounds give a regular tree of ordinary
resolution in at most `2 ^ (32 * m * s)` nodes, with no weakening rule. -/
theorem sparse_tree (idx : Fin d → Fin m) (p : Equiv.Perm (Vertex m))
    (hG : ∀ x y, (∀ u, p x (idx u) = p y (idx u)) → ¬G.Adj x y)
    (hm : 2 ^ d + 1 ≤ 3 * m) (hs : p.support.card ≤ 2 ^ s) (hd : d ≤ s)
    (hms : m ≤ 2 ^ s) (hsp : 1 ≤ s) :
    ∃ k ≤ 2 ^ (32 * m * s), LiteralTree G ∅ ∅ (3 * m * m) k := by
  obtain ⟨k, hk, t⟩ := sparse_tree_count idx p hG hm
  have hbase : 2 ^ d + m * p.support.card ≤ 2 ^ (3 * s) := by
    have h1 : 2 ^ d ≤ 2 ^ (s + s) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : m * p.support.card ≤ 2 ^ (s + s) := by
      rw [pow_add]
      exact Nat.mul_le_mul hms hs
    refine (Nat.add_le_add h1 h2).trans ?_
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hexp : 3 * s * (2 ^ d + 1) + 2 * m + 1 ≤ 32 * m * s := by
    have h1 : 3 * s * (2 ^ d + 1) ≤ 9 * (m * s) := by
      refine (Nat.mul_le_mul_left (3 * s) hm).trans_eq ?_
      ring
    have h2 : m ≤ m * s := Nat.le_mul_of_pos_right m hsp
    have : 0 < 3 * m := (Nat.succ_pos _).trans_le hm
    rw [Nat.mul_assoc 32]
    omega
  refine ⟨k, ?_, t⟩
  calc
    k ≤ 2 * ((2 ^ d + m * p.support.card) ^ (2 ^ d + 1) * 2 ^ (2 * m)) := by omega
    _ ≤ 2 * ((2 ^ (3 * s)) ^ (2 ^ d + 1) * 2 ^ (2 * m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _))
    _ = 2 ^ (3 * s * (2 ^ d + 1) + 2 * m + 1) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, pow_succ' (2 : ℕ) (3 * s * (2 ^ d + 1) + 2 * m)]
    _ ≤ 2 ^ (32 * m * s) := Nat.pow_le_pow_right (by decide) hexp

end BinaryRamsey.Branch
