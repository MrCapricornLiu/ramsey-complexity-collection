module
public import Ramsey.Unary.Sequence

/-! # Compiling a small derivation tree into a topologically ordered PC proof -/
@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Unary

variable {ι V F : Type} [Fintype V] [Field F]

/-- A derivation uses at most n lines, each of degree at most d and with
at most s distinct formal monomials. Only the basic position inputs occur. -/
inductive Small (R : V → V → Prop) (d s : ℕ) : ℕ → MvPolynomial (ι × V) F → Prop
  | input {p} (hp : Initial R (fun _ _ => True) p)
      (hd : p.totalDegree ≤ d) (hs : p.support.card ≤ s) : Small R d s 1 p
  | linear {n m p g} (a b : F) (hp : Small R d s n p) (hg : Small R d s m g)
      (hs : (a • p + b • g).support.card ≤ s) :
      Small R d s (n + m + 1) (a • p + b • g)
  | times {n p} (z : ι × V) (hp : Small R d s n p) (hd : (X z * p).totalDegree ≤ d) :
      Small R d s (n + 1) (X z * p)
  | more {n m p} (hp : Small R d s n p) (hle : n ≤ m) : Small R d s m p

namespace Small
variable [LinearOrder ι] [LinearOrder V] {R : V → V → Prop} {ordered : Bool}
variable {d s n m : ℕ} {p : MvPolynomial (ι × V) F}

private def prefix_ok (R : V → V → Prop) (ordered : Bool) (d s : ℕ)
    (l : Fin n → MvPolynomial (ι × V) F) : Prop :=
  ∀ t, Nonempty (SequenceStep R ordered l t) ∧ (l t).totalDegree ≤ d ∧ (l t).support.card ≤ s

private lemma embed {l : Fin n → MvPolynomial (ι × V) F} {l' : Fin m → MvPolynomial (ι × V) F}
    (h : prefix_ok R ordered d s l) (f : Fin n → Fin m) (hs : StrictMono f)
    (hl : ∀ i, l' (f i) = l i) (t : Fin n) :
    Nonempty (SequenceStep R ordered l' (f t)) ∧ (l' (f t)).totalDegree ≤ d ∧
      (l' (f t)).support.card ≤ s := by
  refine ⟨?_, by rw [hl]; exact (h t).2⟩
  obtain ⟨hh⟩ := (h t).1
  cases hh with
  | input hi => exact ⟨.input (by rwa [hl])⟩
  | order ho i j hij u v hv he => exact ⟨.order ho i j hij u v hv (by rwa [hl])⟩
  | clause i he => exact ⟨.clause i (by rwa [hl])⟩
  | linear j k hj hk a b he => exact ⟨.linear (f j) (f k) (hs hj) (hs hk) a b
      (by rwa [hl,hl,hl])⟩
  | times j hj z he => exact ⟨.times (f j) (hs hj) z (by rwa [hl,hl])⟩

private lemma join {l : Fin n → MvPolynomial (ι × V) F}
    {r : Fin m → MvPolynomial (ι × V) F} (h : prefix_ok R ordered d s l)
    (g : prefix_ok R ordered d s r) : prefix_ok R ordered d s (Fin.append l r) := by
  intro t
  refine Fin.addCases ?_ ?_ t
  · exact embed h (Fin.castAdd m) (fun _ _ hi => hi) (Fin.append_left l r)
  · exact embed g (Fin.natAdd n) (fun _ _ hi => (Fin.natAdd_lt_natAdd_iff n).mpr hi)
      (Fin.append_right l r)

private lemma extend {l : Fin n → MvPolynomial (ι × V) F}
    (h : prefix_ok R ordered d s l) (hd : p.totalDegree ≤ d) (hs : p.support.card ≤ s)
    (ht : Nonempty (SequenceStep R ordered (Fin.snoc l p) (Fin.last n))) :
    prefix_ok R ordered d s (Fin.snoc l p) := by
  intro t
  refine Fin.lastCases ?_ ?_ t
  · exact ⟨ht,by rw [Fin.snoc_last]; exact ⟨hd,hs⟩⟩
  · exact embed h Fin.castSucc (fun _ _ hi => Fin.castSucc_lt_castSucc_iff.mpr hi)
      (Fin.snoc_castSucc _ _)

private lemma realize (h : Small R d s n p) (o : Bool) :
    ∃ m ≤ n, ∃ l : Fin m → MvPolynomial (ι × V) F, prefix_ok R o d s l ∧ ∃ t, l t = p := by
  induction h with
  | @input p h hd hs =>
    exact ⟨1,le_rfl,fun _ => p,fun _ => ⟨⟨.input h⟩,hd,hs⟩,0,rfl⟩
  | @linear n m p g a b _ _ hs hp hg =>
    obtain ⟨u,hu,l,hl,i,hi⟩ := hp
    obtain ⟨v,hv,r,hr,j,hj⟩ := hg
    have hd : (a • p + b • g).totalDegree ≤ d := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_smul_le _ _).trans (hi ▸ (hl i).2.1)
      · exact (totalDegree_smul_le _ _).trans (hj ▸ (hr j).2.1)
    refine ⟨u+v+1,by omega,Fin.snoc (Fin.append l r) (a • p + b • g),
      extend (join hl hr) hd hs ?_,Fin.last _,Fin.snoc_last _ _⟩
    exact ⟨.linear (i.castAdd v).castSucc (j.natAdd u).castSucc (Fin.castSucc_lt_last _)
      (Fin.castSucc_lt_last _) a b (by simp only [Fin.snoc_last,Fin.snoc_castSucc,
        Fin.append_left,Fin.append_right,hi,hj])⟩
  | @times n p z _ hd hp =>
    obtain ⟨u,hu,l,hl,i,hi⟩ := hp
    have hs : (X z * p).support.card ≤ s := by
      rw [support_X_mul,card_map,← hi]
      exact (hl i).2.2
    refine ⟨u+1,by omega,Fin.snoc l (X z * p),extend hl hd hs ?_,
      Fin.last _,Fin.snoc_last _ _⟩
    exact ⟨.times i.castSucc (Fin.castSucc_lt_last i) z
      (by simp only [Fin.snoc_last,Fin.snoc_castSucc,hi,mul_comm])⟩
  | more _ hle ih =>
    obtain ⟨m,hm,hh⟩ := ih
    exact ⟨m,hm.trans hle,hh⟩

theorem sequence (h : Small R d s n (1 : MvPolynomial (ι × V) F)) (o : Bool) :
    ∃ m, ∃ f : Sequence ι F R o m, f.degree ≤ d ∧ f.size ≤ n * s := by
  obtain ⟨m,hm,l,hl,hr⟩ := h.realize o
  let f : Sequence ι F R o m := ⟨l,fun t => Classical.choice (hl t).1,hr⟩
  refine ⟨m,f,Finset.sup_le (fun i _ => (hl i).2.1),?_⟩
  calc
    f.size ≤ ∑ _ : Fin m, s := sum_le_sum fun i _ => (hl i).2.2
    _ = m*s := by simp
    _ ≤ n*s := Nat.mul_le_mul_right s hm

end Small
end Ramsey.Unary
