import Insert
namespace Powers
open List
variable {α : Type} {u v w : List α} {β : Cut} {x b : ℕ}

/-- The two periods commute in the already known common prefix. -/
theorem continuation {l r p j s q : ℕ} (P : Period u l r p) (Q : Period v j s q)
    (pp : 0<p) (pq : 0<q) (a : l+p+q≤x) (c : j+p+q≤x)
    (h : ∀ i<x, u[i]?=v[i]?) : ∀ i<min r s, u[i]?=v[i]? := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro m
    by_cases t : i<x
    · exact h i t
    calc
      u[i]? = u[i-p]? := by
        have e := P (i-p) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at e
        exact e.symm
      _ = v[i-p]? := ih _ (by omega) (by omega)
      _ = v[i-p-q]? := by
        have e := Q (i-p-q) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at e
        exact e.symm
      _ = u[i-p-q]? := (ih _ (by omega) (by omega)).symm
      _ = u[i-q]? := by
        have e := P (i-p-q) (by omega) (by omega)
        rwa [show i-p-q+p=i-q by omega] at e
      _ = v[i-q]? := ih _ (by omega) (by omega)
      _ = v[i]? := by
        have e := Q (i-q) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at e

/-- Once the shorter forbidden factor has been copied to the second output,
both gaps must lie before its end. The two shifted suffixes then agree. -/
theorem finish {g h l r p : ℕ} (f : Free β w) (d : Insertion w u g) (e : Insertion w v h)
    (a : Violation β u l r p) (t : ∀ i<r, u[i]?=v[i]?) : u=v := by
  have q := d.crosses f a
  have k := a.inside
  have y := d.size.2
  have z := e.size.2
  have j := e.crosses f (a.copy (by omega) t)
  apply ext_getElem?
  intro i
  by_cases c : i<r
  · exact t i c
  rw [d.right (by omega),e.right (by omega)]

def Aligned (β : Cut) (w z : List α) (b x : ℕ) :=
  ∃ g l r p, b≤p ∧ p<2*b ∧ l+p+2*b≤x ∧ x≤g ∧ Insertion w z g ∧ Violation β z l r p

theorem Aligned.unique (f : Free β w) (d : Aligned β w u b x) (e : Aligned β w v b x) :
    u=v := by
  obtain ⟨g,l,r,p,_,S,L,U,D,P⟩ := d
  obtain ⟨h,j,s,q,_,T,M,V,E,Q⟩ := e
  have pre : ∀ i<x, u[i]?=v[i]? :=
    fun _ i => (D.left (i.trans_le U)).trans (E.left (i.trans_le V)).symm
  have same := continuation P.periodic Q.periodic P.pos Q.pos (by omega) (by omega) pre
  rcases Nat.le_total r s with t|t
  · rw [min_eq_left t] at same
    exact finish f D E P same
  · rw [min_eq_right t] at same
    exact (finish f E D Q (fun i h => (same i h).symm)).symm
end Powers
