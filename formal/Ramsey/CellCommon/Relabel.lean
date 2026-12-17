module
public import Ramsey.CellCommon.Numbers

/-! # Invariance and the cost of vertex relabelling -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellCommon
open BinaryRamsey CellDag

variable {m : ℕ}

theorem edge_congr {g h : RG m} (he : simple g = simple h) (u v : Vert m) :
    edge g u v = edge h u v := by
  rw [Bool.eq_iff_iff,← simple_adj,← simple_adj,he]

theorem exceptions_congr {g h : RG m} (he : simple g = simple h) (c : Bool) (t : ℕ) :
    exceptions g c t = exceptions h c t := by
  have hn (x) : neighbours g c x = neighbours h c x := by
    ext y
    simp [neighbours,edge_congr he]
  ext v
  simp [exceptions,hn]

theorem edge_reindex {g h : RG m} {u : Equiv.Perm (Vert m)} (he : simple g = reindex u (simple h))
    (x y : Vert m) : edge g x y = edge h (u x) (u y) := by
  rw [Bool.eq_iff_iff,← simple_adj,← simple_adj,he]
  rfl

theorem common_reindex {g h : RG m} {u : Equiv.Perm (Vert m)}
    (he : simple g = reindex u (simple h)) (c : Bool) (T : Finset (Vert m)) :
    (common g c T).image u ⊆ common h c (T.image u) := by
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have hy' : ∀ x ∈ T, x ≠ y ∧ edge g x y = c := by simpa [common,neighbours] using hy
  simp only [common,neighbours,mem_filter,mem_univ,true_and]
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨hn,hc⟩ := hy' x hx
  exact ⟨u.injective.ne hn,(edge_reindex he _ _).symm.trans hc⟩

/-- No union bound over permutations is needed for common neighbours. -/
theorem all_relabellings {h : RG m} (hh : CommonRows h) (u : Equiv.Perm (Vert m))
    (g : RG m) (he : simple g = reindex u (simple h)) : CommonRows g := by
  intro c T hT
  have hcard : (T.image u).card = roots m := (card_image_of_injective _ u.injective).trans hT
  have h := card_le_card (common_reindex he c T)
  rw [card_image_of_injective _ u.injective] at h
  exact h.trans (hh c _ hcard)

def Exceptional (g : RG m) (c : Bool) : Prop :=
  ¬(exceptions g c 81).card ≤ ordinaryCap m ∨ ¬(exceptions g c 65).card ≤ rareCap m

def AnyLabel (c : Bool) (G : SimpleGraph (Vert m)) : Prop :=
  ∃ u : Equiv.Perm (Vert m), ∃ g : RG m, simple g = reindex u G ∧ Exceptional g c

theorem exceptional_transfer (c : Bool) {δ : ℝ}
    (h : (𝔼 g : RG m, flag (Exceptional g c)) ≤ δ) :
    (𝔼 G : SimpleGraph (Vert m), flag (AnyLabel c G)) ≤
      Fintype.card (Equiv.Perm (Vert m)) * δ := by
  apply transformed_bound (fun G => ∃ g : RG m, simple g = G ∧ Exceptional g c) reindex
  rw [← expect_simple]
  refine le_trans ?_ h
  apply expect_le_expect
  intro g _
  apply flag_mono
  rintro ⟨f,he,hf⟩
  unfold Exceptional at hf ⊢
  rwa [exceptions_congr he,exceptions_congr he] at hf

theorem one_colour_labels (c : Bool)
    (h : (𝔼 g : RG m, flag (Exceptional g c)) ≤ 2 * (1/2:ℝ)^(m*2^m + m)) :
    (𝔼 G : SimpleGraph (Vert m), flag (AnyLabel c G)) ≤ 2 * (1/2:ℝ)^m := by
  refine (exceptional_transfer c h).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (absorb_power (permutations_le m)) (by norm_num)

theorem both_colours_labels
    (h : ∀ c, (𝔼 g : RG m, flag (Exceptional g c)) ≤ 2 * (1/2:ℝ)^(m*2^m + m)) :
    (𝔼 G : SimpleGraph (Vert m), flag (∃ c, AnyLabel c G)) ≤ 4 * (1/2:ℝ)^m := by
  have h' := flag_union_bound (fun G : SimpleGraph (Vert m) => ∃ c, AnyLabel c G)
    AnyLabel (fun _ h => h) (fun c => one_colour_labels c (h c))
  refine h'.trans ?_
  rw [Fintype.card_bool]
  push_cast
  exact le_of_eq (by ring)

theorem cover_two {P Q R : Prop} (h : ¬Q → ¬R → ¬P) : flag P ≤ flag Q + flag R := by
  unfold flag
  split_ifs <;> norm_num
  exact (h (by assumption) (by assumption) (by assumption)).elim

def Fails {m : ℕ} (P : RG m → Prop) (G : SimpleGraph (Vert m)) : Prop :=
  ¬∀ (u : Equiv.Perm (Vert m)) (g : RG m), simple g = reindex u G → P g

theorem rows_covered (G : SimpleGraph (Vert m)) :
    flag (Fails RowsOk G) ≤ flag (Fails CommonRows G) + flag (∃ c, AnyLabel c G) := by
  apply cover_two
  intro hc hn h
  apply h
  intro u g he
  have hcommon : CommonRows g := (not_not.mp hc) u g he
  have hg (c : Bool) : ¬Exceptional g c := fun hf => hn ⟨c,u,g,he,hf⟩
  exact ⟨hcommon,fun c => not_not.mp fun hf => hg c (.inl hf),
    fun c => not_not.mp fun hf => hg c (.inr hf)⟩

theorem assemble_with (hc : CommonGoal) (h : SingleGoal) : RowsGoal := by
  filter_upwards [hc,h] with m hcommon hsingle
  have hboth := both_colours_labels (m:=m) hsingle
  have hrows := expect_le_expect (s:=univ) fun G _ => rows_covered (m:=m) G
  rw [expect_add_distrib] at hrows
  exact (hrows.trans (add_le_add hcommon hboth)).trans_eq (by ring)

end Ramsey.CellCommon
