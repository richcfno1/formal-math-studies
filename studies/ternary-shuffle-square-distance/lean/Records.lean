import Packing
namespace Twins
open Finset
variable {r M L i : ℕ} {u : ℕ → Bool}

/-- All runs except the last have capacities 2*X_i+1. -/
abbrev Input (r M : ℕ) := Fin (r-1) → Fin M

def weight (k : ℕ) (x w : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ range k, if x j = i then w j else 0

def degree (c : Chain u r) (w : ℕ → ℕ) (i : ℕ) :=
  weight c.k c.x w i + weight c.k c.y w i

theorem weight_eq {k : ℕ} {x x' w w' : ℕ → ℕ}
    (h : ∀ j, j<k → x j=x' j) (g : ∀ j, j<k → w j=w' j) (i : ℕ) :
    weight k x w i = weight k x' w' i := by
  apply sum_congr rfl
  intro j hj
  rw [h _ (mem_range.mp hj),g _ (mem_range.mp hj)]

theorem alone_even {c : Chain u r} {w : ℕ → ℕ} (h : Alone c i) :
    degree c w i % 2 = 0 := by
  have e : weight c.k c.x w i = weight c.k c.y w i := by
    apply sum_congr rfl
    intro j hj
    simp only [h _ (mem_range.mp hj)]
  rw [degree,e]
  omega

structure Record (u : ℕ → Bool) (X : Input r M) where
  c : Chain u r
  w : ℕ → ℕ
  d : ℕ → ℕ
  small : ∀ j, j<c.k → w j < 2*M
  balance : ∀ i : Fin (r-1), degree c w i.val + d i.val = 2*(X i).val+1

variable {X Y : Input r M}
def Record.P (q : Record u X) := (range (r-1)).filter fun i => q.d i ≠ 0

theorem Record.omitted (q : Record u X) (h : i+1<r) (g : i∉q.P) : q.d i=0 := by
  by_contra p
  exact g (mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩)

theorem Record.away (q : Record u X) (i : ℕ) (h : i+1<r) (g : i∉q.P) :
    ¬Alone q.c i := by
  intro f
  have e := alone_even (w:=q.w) f
  have t := q.balance ⟨i,by omega⟩
  dsimp only at t
  have := q.omitted h g
  omega

def Record.spine (q : Record u X) := range q.c.k ∪ q.P.image (r+·)

def Record.data (q : Record u X) (i : ℕ) := if i<r then q.w i else q.d (i-r)

theorem Record.short (q : Record u X) : q.spine.card ≤ q.c.k + q.P.card := by
  unfold Record.spine
  exact (card_union_le _ _).trans (Nat.add_le_add (card_range _).le card_image_le)

theorem Record.bounds (q : Record u X) : q.spine ⊆ range (2*r) := by
  intro i h
  apply mem_range.mpr
  rcases mem_union.mp h with a|b
  · have := mem_range.mp a
    have := q.c.size
    omega
  obtain ⟨j,g,rfl⟩ := mem_image.mp b
  have := mem_range.mp (mem_filter.mp g).1
  omega

theorem Record.width (q : Record u X) : ∀ i ∈ q.spine, q.data i < 2*M := by
  intro i h
  unfold Record.data
  rcases mem_union.mp h with a|b
  · have g := mem_range.mp a
    have d := q.c.size
    rw [ite_eq_left (by omega : i<r)]
    exact q.small _ g
  obtain ⟨j,g,rfl⟩ := mem_image.mp b
  have f := mem_range.mp (mem_filter.mp g).1
  have t := q.balance ⟨j,f⟩
  dsimp only at t
  rw [ite_eq_right (by omega : ¬r+j<r),Nat.add_sub_cancel_left]
  omega

abbrev Parcel (r M L : ℕ) := (Fin (2*r) → Bool) × (Fin (2*r) → Bool) ×
  (Fin (2*r) → Bool) × (Fin L → Fin (2*M))

noncomputable def Record.pack (q : Record u X) (L : ℕ) (h : 0<M) : Parcel r M L :=
  (bits _ (shifted q.c.k q.c.x), bits _ (shifted q.c.k q.c.y),
    bits _ q.spine,packed L q.spine q.data (by omega))

end Twins
