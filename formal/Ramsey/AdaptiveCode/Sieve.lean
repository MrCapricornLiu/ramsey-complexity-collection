module
public import Ramsey.AdaptiveCode.SieveGoal

/-! # Only operands of a multiplication need low width -/
@[expose] public section
noncomputable section
open Finset Function
namespace Ramsey.AdaptiveCode

variable {ι V X F C : Type} [Field F] [Fintype ι] [DecidableEq ι]
  {D : C → ι → V → F} {P : ι → X → V} {K : Family ι V} {G : Family ι X}
  {U : Submodule F (X → F)} {q : ℕ} {f : Arr ι V F}

private lemma tensor_width {g : ι → V → F} {B : Finset ι}
    (hB : B.card ≤ q) (hg : ∀ i ∉ B, (fun x => g i (P i x)) ∈ U) :
    pull F P (tensor g) ∈ widthSpace U q := by
  apply box_le_width U hB
  refine mem_box.mpr fun i hi a => ?_
  let w := ∏ j ∈ univ.erase i, g j (P j (a j))
  convert U.smul_mem w (hg i hi) using 1
  ext x
  change (∏ j, g j (P j ((update a i x) j))) = w * g i (P i x)
  rw [← mul_prod_erase _ _ (mem_univ i), update_self, mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

private lemma low_width
    (hD : ∀ c, ∃ B : Finset ι, B.card < q+1 ∧ ∀ i ∉ B, (fun x => D c i (P i x)) ∈ U)
    (hf : f ∈ products D) : pull F P f ∈ widthSpace U q := by
  suffices products D ≤ (widthSpace U q).comap (pull F P) from this hf
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨c,rfl⟩
  obtain ⟨B,hB,hg⟩ := hD c
  exact tensor_width (Nat.le_of_lt_succ hB) hg

omit [Fintype ι] in
private lemma start (hq : 2 ≤ q) (h1 : (1 : X → F) ∈ U) (hl : Lift K P G)
    (hf : Initial K f) : pull F P f ∈ idealSpace U G q := by
  obtain ⟨S,hs,dep,hf⟩ := hf
  apply part_le_ideal U G (hs.trans hq)
  refine ⟨fun a ha => hf _ (hl S hs a ha), mem_box.mpr fun i hi a => ?_⟩
  convert U.smul_mem (f (assignment P a)) h1 using 1
  ext x
  change f (assignment P (update a i x)) = f (assignment P a) * 1
  rw [mul_one]
  apply dep
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [assignment,update_of_ne hji]

variable [Fintype X]

private lemma necessary (hq : 2 ≤ q+1) (h1 : (1 : X → F) ∈ U) (hl : Lift K P G)
    (reg : ∀ S : Finset ι, S.card ≤ q+1 → Regular U G S)
    (hD : ∀ c, ∃ B : Finset ι, B.card < q+1 ∧ ∀ i ∉ B, (fun x => D c i (P i x)) ∈ U)
    (hf : Derive K D f) : pull F P f ∈ idealSpace U G (q+1) := by
  induction hf with
  | input h => exact start hq h1 hl h
  | linear a b _ _ hf hg =>
    rw [map_add,map_smul,map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hg)
  | times i u _ hp ih =>
    have h := descend (fun S hs => reg S hs.le) ⟨ih,low_width hD hp⟩
    exact gate_ideal (i := i) (u ∘ P i) h

private lemma obstruction [Nonempty X] (h1 : (1 : X → F) ∈ U)
    (reg : ∀ S : Finset ι, S.card ≤ q → Regular U G S) :
    (1 : Arr ι X F) ∉ idealSpace U G q := by
  induction q with
  | zero =>
    rw [ideal_zero]
    intro h
    have he : (1 : Arr ι X F) = 0 := h
    exact one_ne_zero (congrFun he (fun _ => Classical.arbitrary X))
  | succ q ih =>
    intro h
    apply ih (fun S hs => reg S (hs.trans (Nat.le_succ _)))
    refine descend (fun S hs => reg S hs.le) ⟨h, ?_⟩
    apply box_le_width U (show (∅ : Finset ι).card ≤ q by simp)
    exact mem_box.mpr fun _ _ _ => h1

theorem sieve : SieveGoal := by
  intro ι V X F C fi fx ne dec field K P G U D q hq h1 hl reg hD hd
  cases q with
  | zero => omega
  | succ q => exact obstruction h1 reg (necessary hq h1 hl reg hD hd)

end Ramsey.AdaptiveCode
