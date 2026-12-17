module
public import Ramsey.Signed.Toggle

/-! # Pair coordinates and the internal clique indicators -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
abbrev Edge (r : ℕ) := Fin r × Fin r
abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev BitKey (r n : ℕ) := Vertex r n × Vertex r n

def edges (r : ℕ) := univ.filter fun e : Edge r => e.1 < e.2

variable {r n : ℕ}

@[simp] theorem mem_edges (e : Edge r) : e ∈ edges r ↔ e.1 < e.2 := by simp [edges]

theorem left_lt {i j : Fin r} (h : i < j) (x y : Fin n) :
    left i x < left j y := by
  apply Prod.Lex.left
  exact h

theorem right_lt {i j : Fin r} (h : i < j) (x y : Fin n) :
    right i x < right j y := by
  apply Prod.Lex.left
  exact Nat.add_lt_add_left h _

theorem cross_lt (i j : Fin r) (x y : Fin n) : left i x < right j y := by
  apply Prod.Lex.left
  change i.val < r + j.val
  omega

@[simp] theorem left_eq {i j : Fin r} {x y : Fin n} :
    left i x = left j y ↔ i = j ∧ x = y := by
  change (Fin.castAdd r i, x) = (Fin.castAdd r j, y) ↔ _
  rw [Prod.mk.injEq, (Fin.castAdd_injective r r).eq_iff]

@[simp] theorem right_eq {i j : Fin r} {x y : Fin n} :
    right i x = right j y ↔ i = j ∧ x = y := by
  change (Fin.natAdd r i, x) = (Fin.natAdd r j, y) ↔ _
  rw [Prod.mk.injEq, (Fin.natAdd_injective r r).eq_iff]

theorem graph_lt (ω : Bits r n) {u v : Vertex r n} (h : u < v) :
    (graph ω).Adj u v ↔ ω (u,v) = true := by
  change u ≠ v ∧ ω (min u v, max u v) = true ↔ _
  rw [min_eq_left h.le, max_eq_right h.le, and_iff_right h.ne]

def valPair (e : Edge r) (X : Side r n) : Pair n := (X e.1, X e.2)
def xkey (e : Edge r) (p : Pair n) : BitKey r n := (left e.1 p.1, left e.2 p.2)
def crossKey (i j : Fin r) (x y : Fin n) : BitKey r n := (left i x, right j y)
def ykey (i j : Fin r) (x y : Fin n) : BitKey r n :=
  if i < j then (right i x,right j y) else (right j y,right i x)

def rowSign (ω : Bits r n) (e : Edge r) (X : Side r n) :=
  spin (ω (xkey e (valPair e X)))

def cross (ω : Bits r n) (i j : Fin r) (x y : Fin n) :=
  spin (ω (crossKey i j x y))

def colSign (ω : Bits r n) (i j : Fin r) (x y : Fin n) :=
  spin (ω (ykey i j x y))

def XOK (ω : Bits r n) (X : Side r n) : Prop :=
  ∀ i j, i ≠ j → (graph ω).Adj (left i (X i)) (left j (X j))

def YOK (ω : Bits r n) (Y : Side r n) : Prop :=
  ∀ i j, i ≠ j → (graph ω).Adj (right i (Y i)) (right j (Y j))

theorem col_edge (ω : Bits r n) {i j : Fin r} (h : i ≠ j) (x y : Fin n) :
    (graph ω).Adj (right i x) (right j y) ↔ ω (ykey i j x y) = true := by
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [graph_lt ω (right_lt hl x y), ykey, ite_eq_left hl]
  · rw [SimpleGraph.adj_comm, graph_lt ω (right_lt hl y x), ykey, ite_eq_right hl.not_gt]

theorem cross_edge (ω : Bits r n) (i j : Fin r) (x y : Fin n) :
    (graph ω).Adj (left i x) (right j y) ↔ ω (crossKey i j x y) = true :=
  graph_lt ω (cross_lt i j x y)

end

section
variable {r n : ℕ}

@[simp] theorem xkey_eq {e f : Edge r} {p q : Pair n} :
    xkey e p = xkey f q ↔ e = f ∧ p = q := by
  rcases e with ⟨i,j⟩; rcases f with ⟨i',j'⟩
  rcases p with ⟨x,y⟩; rcases q with ⟨x',y'⟩
  simp only [xkey, Prod.mk.injEq, left_eq]
  tauto

@[simp] theorem crossKey_eq {i j k l : Fin r} {x y u v : Fin n} :
    crossKey i j x y = crossKey k l u v ↔ (i = k ∧ x = u) ∧ (j = l ∧ y = v) := by
  simp [crossKey]

theorem xkey_ne_cross (e : Edge r) (p : Pair n) (i j : Fin r) (x y : Fin n) :
    xkey e p ≠ crossKey i j x y := fun h =>
  (cross_lt e.2 j p.2 y).ne (congrArg Prod.snd h)

theorem ykey_eq {i j k : Fin r} {x y u v : Fin n} :
    ykey i j x y = ykey i k u v ↔ j = k ∧ x = u ∧ y = v := by
  unfold ykey
  split <;> split <;> simp only [Prod.mk.injEq,right_eq] <;> grind

theorem bit_prod {I : Type} (S : Finset I) (f : I → Bool) :
    (∏ i ∈ S, (1 + spin (f i))) = 2^S.card * mark (∀ i ∈ S, f i = true) := by
  by_cases h : ∀ i ∈ S, f i = true
  · rw [mark_of h,mul_one,← prod_const]
    apply prod_congr rfl
    intro i hi
    rw [h i hi]
    norm_num [spin]
  rw [mark_not h, mul_zero]
  push Not at h
  obtain ⟨i,hi,hf⟩ := h
  exact prod_eq_zero hi (by norm_num [spin,hf])

theorem x_product (ω : Bits r n) (X : Side r n) :
    (∏ e ∈ edges r, (1 + rowSign ω e X)) = 2^(edges r).card * mark (XOK ω X) := by
  unfold rowSign
  rw [bit_prod (edges r) (fun e => ω (xkey e (valPair e X)))]
  congr 2
  apply propext
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact (graph_lt ω (left_lt hl _ _)).mpr (h (i,j) ((mem_edges _).mpr hl))
    · exact ((graph_lt ω (left_lt hl _ _)).mpr
        (h (j,i) ((mem_edges _).mpr hl))).symm
  · intro h e he
    have hl := (mem_edges _).mp he
    exact (graph_lt ω (left_lt hl _ _)).mp (h _ _ hl.ne)

end


end Ramsey.Signed
