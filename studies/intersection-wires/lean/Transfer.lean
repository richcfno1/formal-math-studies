import Table
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! # Composition and tensor squares of local restrictions

A presentation is a sum of simple basis tensors indexed by a finite type.
Its scalar evaluations use arbitrary integer covectors at the three sites.
-/

namespace Wire

structure Presentation (E I J K : Type) where
  first : E → I
  second : E → J
  third : E → K

variable {E D I J K : Type}

def square (P : Presentation E I J K) :
    Presentation (E × E) (I × I) (J × J) (K × K) where
  first e := (P.first e.1, P.first e.2)
  second e := (P.second e.1, P.second e.2)
  third e := (P.third e.1, P.third e.2)

def eval [Fintype E] (P : Presentation E I J K)
    (X : I → ℤ) (Y : J → ℤ) (Z : K → ℤ) : ℤ :=
  ∑ e, X (P.first e) * Y (P.second e) * Z (P.third e)

/-- Extract a p-dimensional AC wire and a q-dimensional BC wire simultaneously. -/
def Extracts [Fintype E] (P : Presentation E I J K) (p q : ℕ) : Prop :=
  ∃ (A : I → Fin p → ℤ) (B : J → Fin q → ℤ) (C : K → Fin p × Fin q → ℤ),
    ∀ u v t, eval P (fun i => A i u) (fun j => B j v) (fun k => C k t) =
      if (u,v) = t then 1 else 0

def act [Fintype I] (M : I → I → ℤ) (X : I → ℤ) (i : I) : ℤ :=
  ∑ j, M i j * X j

variable [Fintype E] [Fintype D] [Fintype I] [Fintype J] [Fintype K]

/-- Three integer matrices, tested against arbitrary covectors. -/
def Restricts (P : Presentation E I J K) (Q : Presentation D I J K) : Prop :=
  ∃ (M : I → I → ℤ) (N : J → J → ℤ) (O : K → K → ℤ),
    ∀ X Y Z, eval P (act M X) (act N Y) (act O Z) = eval Q X Y Z

theorem transfer {P : Presentation E I J K} {Q : Presentation D I J K}
    (h : Restricts P Q) {p q} (w : Extracts Q p q) : Extracts P p q := by
  obtain ⟨M, N, O, h⟩ := h
  obtain ⟨A, B, C, w⟩ := w
  refine ⟨fun i u => act M (fun x => A x u) i,
    fun j v => act N (fun x => B x v) j, fun k t => act O (fun x => C x t) k, ?_⟩
  intro u v t
  exact (h _ _ _).trans (w u v t)

def both (M : I → I → ℤ) (i j : I × I) : ℤ := M i.1 j.1 * M i.2 j.2

theorem both_act (M : I → I → ℤ) (X : I × I → ℤ) (i j : I) :
    act (both M) X (i,j) =
    act M (fun y => act M (fun x => X (x,y)) i) j := by
  simp only [act, both, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

theorem square_restriction {P : Presentation E I J K} {Q : Presentation D I J K}
    (h : Restricts P Q) : Restricts (square P) (square Q) := by
  obtain ⟨M, N, O, h⟩ := h
  refine ⟨both M, both N, both O, ?_⟩
  intro X Y Z
  unfold eval at *
  simp only [square, Fintype.sum_prod_type, both_act]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun d e : D =>
    X (Q.first d, Q.first e) * Y (Q.second d, Q.second e) * Z (Q.third d, Q.third e))]
  exact Finset.sum_congr rfl fun d _ => h (fun x => X (x, Q.first d))
    (fun y => Y (y, Q.second d)) (fun z => Z (z, Q.third d))

theorem expand (P : Presentation E I J K)
    (M : I → I → ℤ) (N : J → J → ℤ) (O : K → K → ℤ)
    (X : I → ℤ) (Y : J → ℤ) (Z : K → ℤ) :
    eval P (act M X) (act N Y) (act O Z) =
      ∑ i, ∑ j, ∑ k, (∑ e, M (P.first e) i * N (P.second e) j * O (P.third e) k)
        * (X i * Y j * Z k) := by
  simp only [eval, act, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (γ := J) (α := K)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro e _
  ac_rfl

def table : Presentation (Fin 3 × Fin 3) (Fin 3) (Fin 3) (Fin 7) :=
  ⟨Prod.fst, Prod.snd, fun ij => op ij.1 ij.2⟩

def edges : Presentation (Fin 7) (Fin 3) (Fin 3) (Fin 7) := ⟨a, b, id⟩

theorem forward : Restricts table edges := by
  refine ⟨f, g, l, ?_⟩
  intro X Y Z
  rw [expand]
  simp only [table, Fintype.sum_prod_type, op_to_edges, ite_mul, one_mul, zero_mul]
  simp_rw [Finset.sum_comm (γ := Fin 3) (β := ℤ) (α := Fin 7)]
  simp [edges, eval, ite_and]

theorem backward : Restricts edges table := by
  refine ⟨f', g', l', ?_⟩
  intro X Y Z
  rw [expand]
  simp [edges, edges_to_op, ite_mul, table, eval, Fintype.sum_prod_type]

end Wire
