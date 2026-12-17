module
public import Ramsey.Unary.Pairs

/-! # Joint mass of two cliques under the fair graph law -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Unary.Pairs

variable {V : Type} [LinearOrder V] {h : ℕ}

abbrev Draw (V : Type) := V × V → Bool

def graph (g : Draw V) := rand (fun b => b = true) g

def edges (A : Finset V) := (A ×ˢ A).filter fun x => x.1 < x.2

def base (h : ℕ) := (1/2:ℝ)^(h.choose 2)

private lemma shared (A B : Finset V) :
    edges A ∩ edges B = edges (A ∩ B) := by
  ext x
  simp [edges]
  tauto

private lemma all_edges (g : Draw V) (A : Finset V) :
    complete (graph g) A ↔ ∀ x ∈ edges A, g x = true := by
  constructor
  · rintro ha ⟨u,v⟩ hx
    obtain ⟨hp,hlt⟩ := mem_filter.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    change u < v at hlt
    simpa [min_eq_left hlt.le,max_eq_right hlt.le] using (ha _ hu _ hv hlt.ne).2
  · intro ha u hu v hv hn
    refine ⟨hn,ha _ (mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩)⟩
    · rcases min_choice u v with e|e <;> simp [e,hu,hv]
    · rcases max_choice u v with e|e <;> simp [e,hu,hv]
    · exact min_lt_max.mpr hn

/-- The coordinate splitting argument also used in Ramsey.Local.Color. -/
private lemma coord_mass {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (𝔼 w : ι → Bool, flag (∀ i ∈ S, w i = true)) = (1/2:ℝ)^S.card := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  let t : S → Bool := fun _ => true
  calc
    _ = 𝔼 q : (S → Bool) × ({x // x ∉ S} → Bool), flag (q.1 = t) := by
      apply Fintype.expect_equiv e
      intro w
      apply congrArg flag
      rw [funext_iff]
      simp [e,t,Equiv.piEquivPiSubtypeProd,Subtype.forall]
    _ = 𝔼 w : S → Bool, flag (w = t) := by
      rw [← univ_product_univ,expect_product]
      simp
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      rw [Fintype.sum_eq_single t (fun w hw => by simp [flag,hw])]
      simp [flag,one_div,inv_pow]

variable [Fintype V] {A B : Finset V}

lemma clique_mass (ha : A.card = h) :
    (𝔼 g : Draw V, flag (complete (graph g) A)) = base h := by
  simp_rw [all_edges]
  rw [coord_mass,edges,card_product_filter_lt,ha,base]

lemma pair_mass (ha : A.card = h) (hb : B.card = h) :
    (𝔼 g : Draw V, flag (complete (graph g) A) * flag (complete (graph g) B)) =
      (base h)^2 * (2:ℝ)^((A ∩ B).card.choose 2) := by
  have hu (g : Draw V) : flag (complete (graph g) A) * flag (complete (graph g) B) =
      flag (∀ x ∈ edges A ∪ edges B, g x = true) := by
    rw [all_edges,all_edges,Finset.forall_mem_union]
    unfold flag
    split_ifs <;> first | norm_num1; done | tauto
  have he := card_union_add_card_inter (edges A) (edges B)
  rw [shared,show (edges A).card = h.choose 2 by rw [edges,card_product_filter_lt,ha],
    show (edges B).card = h.choose 2 by rw [edges,card_product_filter_lt,hb],
    show (edges (A ∩ B)).card = (A ∩ B).card.choose 2 by rw [edges,card_product_filter_lt]] at he
  simp_rw [hu]
  rw [coord_mass,base,sq,← pow_add,← he,pow_add,mul_assoc,← mul_pow]
  norm_num

lemma half_rate : rate (fun b : Bool => b = true) = 1/2 := by
  rw [rate,Fintype.expect_eq_sum_div_card]
  simp [flag]

end Ramsey.Unary.Pairs
