module
public import Ramsey.Core.Cost

@[expose] public section

/-! # Assigning heavy positions

Start with a maximal partial injection into a cheap homogeneous set.
A position can become heavy when earlier choices impose too many unary
constraints. This test is monotone on extensions. The price bound makes
it impossible to run out of labels before every remaining position is light.
-/

noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Core.Requests

variable {I V R : Type} [Fintype I] [Fintype V] [Fintype R]
variable (D : Requests I V R)

def Ready (C : Finset V) (H : Finset I) (f : I → V) : Prop :=
  Set.InjOn f (H : Set I) ∧ (∀ b ∈ H, f b ∈ C) ∧
    (∀ b ∈ H, D.cheap C b (f b)) ∧
    ∀ b ∈ H, (Fintype.card V)^2 < D.load H f b

omit [Fintype I] in
private theorem monotone {H T : Finset I} {f g : I → V}
    (ht : H ⊆ T) (hf : ∀ b ∈ H, f b = g b) (b : I) :
    D.load H f b ≤ D.load T g b := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro r hr
  obtain ⟨hr,hb⟩ := mem_filter.mp hr
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hr
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,ht ha,by rwa [← hf _ ha]⟩,hb⟩

omit [Fintype I] in
private theorem enlarge {C : Finset V} {H : Finset I} {f : I → V} (hf : D.Ready C H f)
    {b : I} (hb : b ∉ H) (hw : (Fintype.card V)^2 < D.load H f b)
    (hsize : 2*H.card < C.card) : ∃ g, D.Ready C (insert b H) g := by
  obtain ⟨x,hx,hn,hcheap⟩ := D.available C (H.image f)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) hsize) b
  let g := Function.update f b x
  have hg (i) (hi : i ∈ H) : f i = g i :=
    (Function.update_of_ne (show i ≠ b by rintro rfl; contradiction) _ _).symm
  have hgb : g b = x := Function.update_self _ _ _
  have hmono := D.monotone (subset_insert b H) hg
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i hi j hj h
    rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
    · rfl
    · exact (hn (mem_image.mpr ⟨j,hj',(hg j hj').trans (h.symm.trans hgb)⟩)).elim
    · exact (hn (mem_image.mpr ⟨i,hi',(hg i hi').trans (h.trans hgb)⟩)).elim
    · exact hf.1 hi' hj' ((hg i hi').trans (h.trans (hg j hj').symm))
  · rw [forall_mem_insert]
    exact ⟨hgb.symm ▸ hx,fun i hi => (hg _ hi) ▸ hf.2.1 i hi⟩
  · rw [forall_mem_insert]
    exact ⟨hgb.symm ▸ hcheap,fun i hi => (hg _ hi) ▸ hf.2.2.1 i hi⟩
  · rw [forall_mem_insert]
    exact ⟨hw.trans_le (hmono _),fun i hi => (hf.2.2.2 i hi).trans_le (hmono _)⟩

/-- There are fewer than half as many heavy positions as cheap labels. -/
private theorem room [Nonempty V] {m : ℕ} (hm : 4 ≤ m)
    (ht : 1024 * Fintype.card R ≤ m * (Fintype.card V)^2)
    {C : Finset V} (hc : m ≤ 4 * C.card)
    (hw : ∀ x ∈ C, Fintype.card V * (∑ b, D.price b x) ≤ 4 * Fintype.card R)
    {H : Finset I} {f : I → V} (hf : D.Ready C H f) :
    2 * H.card < C.card := by
  let n := Fintype.card V ^ 2
  have hp : 0 < n := pow_pos Fintype.card_pos _
  have h₁ : H.card * n ≤ 80 * Fintype.card R := calc
    _ = ∑ _b ∈ H, n := by simp
    _ ≤ ∑ b ∈ H, D.load H f b := sum_le_sum fun b hb => (hf.2.2.2 b hb).le
    _ ≤ ∑ b, D.load H f b := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ _ := D.load_sum (by omega) hw hf.2.2.1
  have h₂ : 1024 * Fintype.card R ≤ 4 * C.card * n :=
    ht.trans (Nat.mul_le_mul_right _ hc)
  have h₃ : 0 < C.card * n := Nat.mul_pos (by omega) hp
  apply Nat.lt_of_mul_lt_mul_right _ (a:=n)
  rw [Nat.mul_assoc] at h₂ ⊢
  omega

theorem assign [Nonempty V] (g : BitsGraph V) (m : ℕ) (hm : 4 ≤ m)
    (hv : Fintype.card V = 2^m) (ht : 1024 * Fintype.card R ≤ m * (Fintype.card V)^2) :
    ∃ (c : Bool) (H : Finset I) (f : I → V),
      (∀ i ∈ H, ∀ j ∈ H, i ≠ j → f i ≠ f j ∧ edge g (f i) (f j) = c) ∧
      ∀ b ∉ H, D.load H f b ≤ (Fintype.card V)^2 := by
  obtain ⟨c,C,hc,hsize,hprice⟩ := cluster g m hm hv (fun x => ∑ b, D.price b x)
  have hw (x) (hx : x ∈ C) : Fintype.card V * (∑ b, D.price b x) ≤ 4 * Fintype.card R :=
    (hprice x hx).trans (by have := D.price_sum; omega)
  let T := univ.filter fun H : Finset I => ∃ f, D.Ready C H f
  have hT : T.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ => Classical.arbitrary V,?_⟩⟩
    simp [Ready]
  obtain ⟨H,hh,hmax⟩ := T.exists_max_image card hT
  obtain ⟨f,hf⟩ := (mem_filter.mp hh).2
  have hroom := D.room hm ht hsize hw hf
  refine ⟨c,H,f,?_,?_⟩
  · intro i hi j hj hij
    have hn : f i ≠ f j := fun e => hij (hf.1 hi hj e)
    exact ⟨hn,hc _ (hf.2.1 _ hi) _ (hf.2.1 _ hj) hn⟩
  intro b hb
  by_contra! h
  have hh' := hmax (insert b H) (mem_filter.mpr ⟨mem_univ _,D.enlarge hf hb h hroom⟩)
  rw [card_insert_of_notMem hb] at hh'
  omega

end Ramsey.Core.Requests
