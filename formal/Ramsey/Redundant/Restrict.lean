module
public import Ramsey.Redundant.Sole

/-! # Restricting strict proofs while deleting zero inputs -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {w n : ℕ}

def pull (u : Point σ → Point σ) : Func σ →ₗ[K] Func σ where
  toFun f x := f (u x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Parity (coord one_V V_mono mul_V)

theorem pull_V (u : Point σ → Point σ)
    (hu : ∀ z, pull u (coord z) ∈ V σ 1) {f : Func σ} (hf : f ∈ V σ w) :
    pull u f ∈ V σ w := by
  suffices V σ w ≤ (V σ w).comap (pull u) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  apply V_mono σ hs
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    have he : pull u (bitMon K (∅ : Finset σ)) = 1 := by
      funext a
      simp [pull,bitMon]
    rw [he]
    exact one_V _ _
  | @insert z s hz ih =>
    have he : pull u (bitMon K (insert z s)) =
        pull u (bitMon K s) * pull u (coord z) := by
      funext a
      simp [pull,bitMon,prod_insert hz,coord,mul_comm]
    rw [he,card_insert_of_notMem hz]
    exact mul_V ih (hu z)

theorem pull_product (u : Point σ → Point σ)
    (hu : ∀ z, pull u (coord z) ∈ V σ 1) {f : Func σ} (hf : Parity.IsProduct w f) :
    Parity.IsProduct w (pull u f) := by
  obtain ⟨ι,S,p,hp,rfl⟩ := hf
  refine ⟨ι,S,fun i => pull u (p i),fun i hi => pull_V u hu (hp i hi),?_⟩
  funext x
  change (∏ i ∈ S, p i) (u x) = _
  rw [prod_apply,prod_apply]
  rfl

variable {A E : Set (Func σ)} {D : Space σ}

private theorem join {f g h : Func σ} (l : f = 0 ∨ Der A D f) (r : g = 0 ∨ Der A D g)
    (hd : h ∈ D) (hs : ∀ x, h x ≠ 0 → f x ≠ 0 ∨ g x ≠ 0) :
    h = 0 ∨ Der A D h := by
  rcases l with rfl | l <;> rcases r with rfl | r
  · left
    funext x
    exact by_contra fun hn => (hs x hn).elim (· rfl) (· rfl)
  · exact .inr (r.merge r hd fun x hx => .inl ((hs x hx).resolve_left fun hn => hn rfl))
  · exact .inr (l.merge l hd fun x hx => .inl ((hs x hx).resolve_right fun hn => hn rfl))
  exact .inr (l.merge r hd hs)

theorem translate [Fintype σ] (u : Point σ → Point σ)
    (hu : ∀ z, pull u (coord z) ∈ V σ 1)
    (ha : ∀ f ∈ A, pull u f = 0 ∨ pull u f ∈ E) (π : ProductProof (Raw A) w n) :
    ∃ s ∈ Counts E w, s ≤ π.used.card := by
  let B := π.used.image (pull u)
  let D := span K (↑B : Set (Func σ))
  have hd (i) : pull u (π.line i) ∈ D := by
    rw [π.shape,map_sum]
    apply Submodule.sum_mem
    intro j _
    by_cases hz : π.term i j = 0
    · rw [hz,map_zero]
      exact zero_mem _
    exact subset_span (mem_image_of_mem _ ((π.mem_used _).mpr ⟨hz,i,j,rfl⟩))
  have h (i) : pull u (π.line i) = 0 ∨ Der E D (pull u (π.line i)) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases π.rule i with hi | ⟨j,k,hj,hk,hr⟩
      · exact (ha _ ((raw_iff _).mp hi)).imp_right fun h => .input h (hd i)
      exact join (ih j hj) (ih k hk) (hd i) (fun x => hr (u x))
  obtain ⟨i,hi⟩ := π.root
  have hroot := h i
  rw [hi,show pull u 1 = 1 from rfl] at hroot
  obtain ⟨s,hs,hle⟩ := (hroot.resolve_left one_ne_zero).to_counts (w:=w) (by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    obtain ⟨_,j,k,rfl⟩ := (π.mem_used g).mp hg
    exact pull_product u hu (π.product j k))
  exact ⟨s,hs,hle.trans card_image_le⟩

end Ramsey.Redundant
