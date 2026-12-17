module
public import Ramsey.Palette.Marginal

@[expose] public section
/-! # Local measures on injections in every characteristic -/

noncomputable section
open Function Equiv Finset
namespace Ramsey.Palette

variable {ι C F : Type} [DecidableEq ι] [Field F]
variable {S T : Finset ι} {f : Arr ι C F}

variable [DecidableEq C] {R : Finset C}

/-- Sum over the whole permutation group. The total mass may be zero. -/
def orbit (a : ι → ↥R) : Arr ι C F →ₗ[F] F where
  toFun f := ∑ p : Perm ↥R, f fun j => (p (a j)).val
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib]
  map_smul' r f := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem orbit_consistent {a b : ι → ↥R} (ha : Set.InjOn a ↑S) (hb : Set.InjOn b ↑T)
    (hf : supported (S ∩ T) f) : orbit a f = orbit b f := by
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair
    (fun j : ↥(S ∩ T) => b j) (fun j : ↥(S ∩ T) => a j)
    (fun x y h => Subtype.ext (hb (mem_inter.mp x.2).2 (mem_inter.mp y.2).2 h))
    (fun x y h => Subtype.ext (ha (mem_inter.mp x.2).1 (mem_inter.mp y.2).1 h))
  apply Fintype.sum_equiv (Equiv.mulRight p)
  intro e
  apply hf
  intro j hj
  change (e (a j)).val = (e (p (b j))).val
  rw [show p (b j) = a j from hp ⟨j,hj⟩]

omit [DecidableEq ι] in
theorem orbit_zero {a : ι → ↥R} (ha : Set.InjOn a ↑S)
    (hf : f ∈ vanish F ((board id R).K S)) : orbit a f = 0 := by
  apply sum_eq_zero
  intro p _
  apply hf
  exact ⟨fun j _ => (p (a j)).property,
    fun j hj k hk he => ha hj hk (p.injective (Subtype.ext he))⟩

omit [DecidableEq ι] in
theorem orbit_test {a : ι → ↥R} (ha : Set.InjOn a ↑S) (hc : S.card = R.card) :
    ∃ f : Arr ι C F, supported S f ∧ orbit a f = 1 := by
  classical
  let f : Arr ι C F := fun x => if ∀ j ∈ S, x j = (a j).val then 1 else 0
  have hall : S.image a = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_coe,card_image_of_injOn ha,hc]
  refine ⟨f,fun x y he => ?_,?_⟩
  · unfold f
    congr 1
    exact propext (forall_congr' fun j => forall_congr' (fun hj => by rw [he j hj]))
  change ∑ p : Perm ↥R, f (fun j => (p (a j)).val) = 1
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [f]
  intro p _ hp
  apply ite_eq_right
  intro he
  apply hp
  apply Perm.ext
  intro c
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (hall.symm ▸ mem_univ c : c ∈ S.image a)
  exact Subtype.ext (he j hj)

variable [Fintype ι]

/-- Every top coordinate set of size |R| retains a nonzero indicator.
Lower marginals can vanish, for instance if the characteristic divides |R|!. -/
theorem survives_plain (hr : R.Nonempty) (hs : S.card = R.card) :
    ∃ f : Arr ι C F, supported S f ∧ f ∉ idealSpace (plain C F) (board id R) R.card := by
  classical
  obtain ⟨c,hc⟩ := hr
  let _ : Nonempty ↥R := ⟨⟨c,hc⟩⟩
  have he (T : Finset ι) : ∃ a : ι → ↥R, T.card ≤ R.card → Set.InjOn a ↑T := by
    by_cases h : T.card ≤ R.card
    · obtain ⟨D,-,hd⟩ := exists_subset_card_eq (show T.card ≤ (univ : Finset ↥R).card by simpa)
      obtain ⟨a,-,ha⟩ := assign T D hd.symm
      exact ⟨a,fun _ => ha⟩
    exact ⟨fun _ => ⟨c,hc⟩,fun h' => False.elim (h h')⟩
  choose a ha using he
  let A := (univ : Finset (Finset ι)).filter fun T => T.card ≤ R.card
  have hm (T) : T ∈ A ↔ T.card ≤ R.card := by simp [A]
  obtain ⟨L,hL⟩ := glue_forms A (fun _ => c) (fun T => orbit (F := F) (a T))
    (fun U hu T ht _ hf => orbit_consistent (ha U ((hm U).mp hu)) (ha T ((hm T).mp ht)) hf)
  have hzero : idealSpace (plain C F) (board id R) R.card ≤ LinearMap.ker L := by
    refine iSup₂_le fun T ht g hg => ?_
    change L g = 0
    rw [hL T ((hm T).mpr ht) g (supported_of_box hg.2)]
    exact orbit_zero (ha T ht) hg.1
  obtain ⟨f,hf,h1⟩ := orbit_test (F := F) (ha S hs.le) hs
  refine ⟨f,hf,fun h => (one_ne_zero : (1 : F) ≠ 0) ?_⟩
  exact h1.symm.trans ((hL S ((hm S).mpr hs.le) f hf).symm.trans (hzero h))

end Ramsey.Palette
