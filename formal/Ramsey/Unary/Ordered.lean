module
public import Ramsey.Unary.Fixed
public import Ramsey.Unary.PackingLaw
public import Ramsey.Unary.Prune
public import Ramsey.Unary.Transport

/-! # Choosing the ordering after seeing the graph -/
@[expose] public section
noncomputable section
namespace Ramsey.Unary

lemma sorted_of_packed {V : Type} [Fintype V] {R : V → V → Prop} {k a q : ℕ} {p r s : ℝ}
    (hn : 6*k*a ≤ Fintype.card V) (h : Room (Fintype.card V) k a q p r s)
    (sym : ∀ x y, R x y → R y x) (hc : ¬ hasClique R k)
    (hp : Packed R a (tries (Fintype.card V) (2*q-2) p) (2*q-2) (quota a (2*q-2) p)) :
    Sorted k q s R := by
  refine ⟨hc, ?_⟩
  intro o
  have hn' : (2*k)*(3*a) ≤ Fintype.card V := by convert hn using 1; ring
  obtain ⟨B,hs,hd,ho⟩ := ordered_pools hn'
  obtain ⟨ht,hw⟩ := h.attempts rfl
  obtain ⟨Z,f,hm⟩ := prune ht h.a_pos hw hp B hs hd
  let A : Fin k → V → Prop := fun i v => v ∈ B (f i) ∧ v ∉ Z
  have sep : ∀ i j, i < j → ∀ u v, A i u → A j v → u < v :=
    fun i j hij u v hu hv => ho _ _ (f.strictMono hij) u v hu.1 hv.1
  have hsym : ∀ x y, fill R Z x y → fill R Z y x := by
    rintro x y ⟨hne,hx|hy|hr⟩
    · exact ⟨hne.symm,.inr (.inl hx)⟩
    · exact ⟨hne.symm,.inl hy⟩
    · exact ⟨hne.symm,.inr (.inr (sym _ _ hr))⟩
  have h' : Room (Fintype.card V) (Fintype.card (Fin k)) a q p r s := by simpa using h
  have low := h'.hard hsym (fun _ h => h.1 rfl) hm
  refine line_bound_of_charged R h.s_pos ?_
  intro F _ n π
  exact low F _ ((π.proves A h.q_ge (fun _ => sep)).fill_outside Z
    (fun _ _ hv => hv.2) h.q_ge)

theorem sorted : SortedGoal := by
  intro V _ _ k a q p r s hn h
  have hb := (packing_probability (V := V) h.p_pos.le h.p_le a _ _ _).trans
    (h.packing_error rfl)
  apply fail_bound h.p_pos.le h.p_le hb
  intro R sym _ hc hp
  exact sorted_of_packed hn h sym hc hp

end Ramsey.Unary
