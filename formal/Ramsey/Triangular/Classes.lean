module
public import Ramsey.Triangular.Multi
public import Ramsey.Exposure.Pairs

/-! # Repeated-coordinate classes in the one-layer case -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
variable {t n : ℕ}

def limit (t : ℕ) := 16 * Nat.clog 2 t

theorem limit_real (t : ℕ) : (limit t:ℝ) = 16*bits t := by simp [limit,bits]

abbrev Single (n t : ℕ) := Labels (Fin n) t 1

def coord (a : Lab t 1) (d : Bool) : Addr (t-1) := if d then (a 0).u else (a 0).w

def block (x : Single n t) (d : Bool) (a : Addr (t-1)) (S : Site n) : Site n :=
  S.filter (fun i => coord (x i) d = a)

def exposed (x : Single n t) : Finset (Site n) :=
  univ.biUnion fun d => univ.biUnion fun a => pairs (block x d a univ)

theorem inside_class (x : Single n t) {e : Site n} (he : e.card = 2)
    (d : Bool) (a : Addr (t-1)) (h : ∀ i ∈ e, coord (x i) d = a) : e ∈ exposed x := by
  refine mem_biUnion.mpr ⟨d,mem_univ _,mem_biUnion.mpr
    ⟨a,mem_univ _,mem_powersetCard.mpr ⟨?_,he⟩⟩⟩
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩

theorem fresh_pair (x : Single n t) {e : Site n} (he : e.card = 2)
    (h : e ∉ exposed x) : g x e = 0 := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
  have hv (i : Fin n) : row x 0 i ≠ 0 := by
    intro h₀
    have hu : dotProduct (row x 0 i) (col x 0 i) = 1 := Cell.diag _
    simp [h₀] at hu
  have hw (i : Fin n) : col x 0 i ≠ 0 := by
    intro h₀
    have hu : dotProduct (row x 0 i) (col x 0 i) = 1 := Cell.diag _
    simp [h₀] at hu
  have hd (d : Bool) : coord (x i) d ≠ coord (x j) d := by
    intro a
    apply h
    exact inside_class x he d (coord (x j) d) (by simp [a])
  rw [g,Fin.sum_univ_one,Exposure.nu_pair _ hv _ _ hij,
    Exposure.nu_pair _ hw _ _ hij,ite_eq_right (show row x 0 i ≠ row x 0 j from hd true),
    ite_eq_right (show col x 0 i ≠ col x 0 j from hd false)]

def inClass (x : Single n t) (y : Paint n) (T : Site n) : Prop :=
  ∃ b : Bool, ∃ d : Bool, ∃ a : Addr (t-1),
    (∀ i ∈ T, coord (x i) d = a) ∧ ColourLoad.Same (pairs T) y b

def remove (x : Single n t) (y : Paint n) : Site n :=
  ((univ.powersetCard (limit t)).filter (inClass x y)).biUnion id

theorem block_size {x : Single n t} {y : Paint n} {S : Site n}
    (hd : Disjoint S (remove x y))
    (hc : ∃ b, ∀ e ∈ pairs S ∩ exposed x, y e = b)
    (J : Site n) (hj : J ⊆ S) (d : Bool) (a : Addr (t-1)) (ht : 0 < limit t) :
    (block x d a J).card < limit t := by
  by_contra! hn
  obtain ⟨T,hT,ht'⟩ := exists_subset_card_eq hn
  have hjs : T ⊆ S := hT.trans ((filter_subset _ _).trans hj)
  have he (i : Fin n) (hi : i ∈ T) : coord (x i) d = a := (mem_filter.mp (hT hi)).2
  obtain ⟨b,hb⟩ := hc
  have hp : inClass x y T := by
    refine ⟨b,d,a,he,fun e he' => hb e (mem_inter.mpr ⟨powersetCard_mono hjs he',?_⟩)⟩
    obtain ⟨ha,hk⟩ := mem_powersetCard.mp he'
    exact inside_class x hk d a (fun i hi => he i (ha hi))
  obtain ⟨i,hi⟩ := card_pos.mp (ht.trans_eq ht'.symm)
  exact disjoint_left.mp hd (hjs hi) (mem_biUnion.mpr ⟨T,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ht'⟩,hp⟩,hi⟩)

end Ramsey.Triangular
