module
public import Ramsey.LowGraph

@[expose] public section

/-! # Low-degree adjacency columns obstruct the two-position test

On two positions the nonedge indicator vanishes on all cliques. If it is
low in the first position, detection with no other low positions forces
it to vanish everywhere. Applying this to every pair gives a clique.
-/

noncomputable section
open Function
namespace Ramsey.Parity

/-- Setting the prefix bits to constants cannot increase the degree. -/
private theorem V_embedLabel {ι α β γ : Type} (e : γ ⊕ β ≃ α) (p : ι → γ → Bool)
    (i : ι) {d : ℕ} {f : Func α} (hf : f ∈ V α d) :
    (fun x => f (embedLabel e p i x)) ∈ V β d := by
  classical
  have hc (z : α) : (fun x => coord z (embedLabel e p i x)) ∈ V β 1 := by
    obtain ⟨z, rfl⟩ := e.surjective z
    cases z with
    | inl z =>
      cases h : p i z <;> simp [coord, embedLabel, h]
      · exact Submodule.zero_mem _
      · exact one_V _ _
    | inr z =>
      simp [coord, embedLabel]
      exact coord_V z
  refine Submodule.span_induction (p := fun u _ =>
    (fun x => u (embedLabel e p i x)) ∈ V β d) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨s, hs, rfl⟩
    apply V_mono β hs
    clear hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [bitMon, Finset.prod_empty, Finset.card_empty]
      exact one_V _ _
    | @insert z s hz ih =>
      have he : (fun x => bitMon K (insert z s) (embedLabel e p i x)) =
          (fun x => bitMon K s (embedLabel e p i x)) *
          (fun x => coord z (embedLabel e p i x)) := by
        funext x
        simp [bitMon, coord, Finset.prod_insert hz, mul_comm]
      rw [Finset.card_insert_of_notMem hz, he]
      exact mul_V ih (hc z)
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ hu hv => Submodule.add_mem _ hu hv
  · exact fun c _ _ hu => Submodule.smul_mem _ c hu

/-- In a Ramsey graph whose adjacency columns have degree at most `b / 32`,
no disjoint family of subcubes of dimension `b ≥ 16` passes the test. -/
theorem low_fails {a b m d : ℕ} {g : RG m} (hg : LowGraph d g)
    (hbad : ¬RamseyBad (Positions m) g) (e : Fin a ⊕ Fin b ≃ Fin m)
    (p : Positions m → Vert a) (hp : Injective p) (hb : 16 ≤ b) (hd : d ≤ b/32) :
    ¬Tested K e p g := by
  intro ht
  let u : Vert b := fun _ => false
  let v := embedLabel e p
  apply hbad
  refine ⟨fun i => v i u, true, ?_, ?_⟩
  · intro i j he
    apply hp
    simpa only [v, pref_embed] using congrArg (pref e) he
  intro i j hij
  let f : Arr (Positions m) (Vert b) K := fun x =>
    1 - BinaryRamsey.bit (edge g (v i (x i)) (v j (x j)))
  have hlow : f ∈ low (V (Fin b) (b/32)) i := by
    intro x
    simp only [f, update_self, update_of_ne hij.symm]
    exact Submodule.sub_mem _ (one_V _ _)
      (V_mono _ hd (V_embedLabel e p i (hg (v j (x j)))))
  let H := sampled (alwaysOn (Positions m)) (restrictRows v g)
  have hvan : f ∈ vanish K (H.K {i, j}) := by
    intro x hx
    have hed : edge g (v i (x i)) (v j (x j)) = true :=
      Bool.xor_iff_ne.mpr (hx.2 i (by simp) j (by simp) hij)
    simp [f, hed, BinaryRamsey.bit]
  have hcard : ({i, j} : Finset (Positions m)).card ≤ b / 8 := by
    simp [hij]
    omega
  have det := ht {i, j} hcard i (by simp) ∅ (Finset.empty_subset _)
  have herase : ({i, j} : Finset (Positions m)).erase i = {j} := by simp [hij]
  rw [Detects, herase] at det
  simp [lows] at det
  have hok : H.K {j} (fun _ => u) := by simp [H, sampled, alwaysOn]
  have hzero : f (fun _ => u) = 0 := det ⟨hlow, hvan⟩ _ hok
  cases h : edge g (v i u) (v j u) <;> simp [f, h, BinaryRamsey.bit] at hzero ⊢

end Ramsey.Parity
