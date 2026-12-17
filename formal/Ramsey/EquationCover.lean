module
public import Ramsey.ResPC

@[expose] public section

/-! # Input covers for semantic resolution over equations

Trace a set of lines backwards in the proof DAG, processing the largest
index first. A binary inference adds at most one pending line, while an
input removes one. Sets account for shared premises and repeated inputs.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey

variable {σ F : Type} [Field F] {a n : ℕ} {A : Set (MvPolynomial σ F)}

/-- Cover every assignment falsifying at least one pending line. The first
`t` lines contain all pending lines and all their possible predecessors. -/
private theorem ResPC.cover_before (π : ResPC A a n) (t : ℕ) (G : Finset (Fin n))
    (hG : ∀ i ∈ G, i.val < t) :
    ∃ U : Finset (MvPolynomial σ F), (↑U : Set (MvPolynomial σ F)) ⊆ A ∧
      (∀ x, (∃ i ∈ G, falsifies (π.line i) x) → ∃ P ∈ U, booleanEval P x = 1) ∧
      2 * U.card ≤ t + G.card := by
  induction t using Nat.strong_induction_on generalizing G with
  | h t ih =>
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    let i := G.max' hne
    have hi : i ∈ G := G.max'_mem hne
    have hit := hG i hi
    have earlier : ∀ j ∈ G.erase i, j.val < i.val := by
      intro j hj
      obtain ⟨hne', hj'⟩ := Finset.mem_erase.mp hj
      exact Fin.lt_def.mp (lt_of_le_of_ne (G.le_max' j hj') hne')
    have count := Finset.card_erase_add_one hi
    have split (x : σ → Bool) :
        (∃ l ∈ G, falsifies (π.line l) x) ↔
        falsifies (π.line i) x ∨ ∃ l ∈ G.erase i, falsifies (π.line l) x := by
      simpa only [Finset.insert_erase hi] using
        Finset.exists_mem_insert i (G.erase i) (fun l => falsifies (π.line l) x)
    rcases π.rule i with ⟨p, hp, h⟩ | ⟨j, k, hj, hk, h⟩
    · obtain ⟨U, hU, hc, hb⟩ := ih i.val hit (G.erase i) earlier
      refine ⟨insert p U, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hp hU
      · intro x hx
        rw [Finset.exists_mem_insert]
        exact ((split x).mp hx).imp (h x) (hc x)
      · have := Finset.card_insert_le p U
        omega
    · have hG' : ∀ l ∈ insert j (insert k (G.erase i)), l.val < i.val := by
        rw [Finset.forall_mem_insert, Finset.forall_mem_insert]
        exact ⟨hj, hk, earlier⟩
      obtain ⟨U, hU, hc, hb⟩ := ih i.val hit _ hG'
      refine ⟨U, hU, ?_, ?_⟩
      · intro x hx
        apply hc x
        rw [Finset.exists_mem_insert, Finset.exists_mem_insert, ← or_assoc]
        exact ((split x).mp hx).imp_left (h x)
      · have hjc := Finset.card_insert_le j (insert k (G.erase i))
        have hkc := Finset.card_insert_le k (G.erase i)
        omega

/-- A refutation with `n` lines yields a cover of all Boolean assignments
by at most `(n + 1) / 2` distinct input falsity indicators. -/
theorem ResPC.small_cover (π : ResPC A a n) :
    ∃ U : Finset (MvPolynomial σ F), (↑U : Set (MvPolynomial σ F)) ⊆ A ∧
      (∀ x, ∃ P ∈ U, booleanEval P x = 1) ∧ 2 * U.card ≤ n + 1 := by
  obtain ⟨i, hi⟩ := π.root
  obtain ⟨U, hU, hc, hb⟩ := π.cover_before n {i} (fun j _ => j.isLt)
  exact ⟨U, hU, fun x => hc x ⟨i, Finset.mem_singleton_self _, hi x⟩, by simpa using hb⟩

end Ramsey
