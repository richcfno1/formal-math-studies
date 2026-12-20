import Regular
namespace Twins
open Finset
variable {u : ℕ → Bool} {r p m n : ℕ} {c : Chain u r}

/-- Every edge incident with this vertex is a loop. -/
def Alone (c : Chain u r) (i : ℕ) :=
  ∀ l, l<c.k → (c.x l = i ↔ c.y l = i)

theorem Regular.later (h : Regular c p m) (a : ¬ Alone c (anchor p)) :
    p < c.y (m+2)/7 ∧ u p = u (c.y (m+2)/7) := by
  have y := anchor_eq h.2.1 h.identify
  have g := c.xy (m+2) (by have := h.1; omega)
  have t : c.x (m+2) ≠ c.y (m+2) := fun e => a (h.isolated e)
  have x := h.2.1
  unfold anchor at x y
  exact ⟨by omega,y.2⟩

theorem Regular.ordered {p' m' : ℕ} (h : Regular c p m) (g : Regular c p' m')
    (v : p<p') : c.y (m+2)/7 < c.y (m'+2)/7 := by
  have d := h.1
  have f := g.1
  have b := h.2.1
  have w := g.2.1
  have y := (anchor_eq b h.identify).1
  have z := (anchor_eq w g.identify).1
  unfold anchor at b w y z
  have s : m+3 ≤ m'+2 := by
    by_contra! t
    have := c.xm (m'+2) (m+2) (by omega) (by omega)
    omega
  have := c.ym _ _ s (by omega)
  have := h.next.2
  omega

theorem regular_trace {c : Chain u (7*n)} {s : Finset ℕ} (h : m ≤ s.card)
    (ok : ∀ j ∈ s, j<n ∧ anchor j+3 ∉ c.faults ∧ ¬Alone c (anchor j)) :
    SelfMatch u n m := by
  obtain ⟨t,ts,b⟩ := exists_subset_card_eq h
  let f := t.orderEmbOfFin b
  have w := fun i => ok (f i) (ts (orderEmbOfFin_mem _ _ _))
  have H : ∀ i, ∃ l, Regular c (f i) l := by
    intro i
    apply c.regular _ (w i).2.1
    have := (w i).1
    unfold anchor
    omega
  choose l a using H
  let X : Fin m → Fin n := fun i => ⟨f i,(w i).1⟩
  have e : ∀ i, c.y (l i+2)/7 < n := by
    intro i
    have b' := (a i).1
    have := c.yr (l i+2) (by omega)
    omega
  let Y : Fin m → Fin n := fun i => ⟨_,e i⟩
  have xs : StrictMono X := fun _ _ ij => f.strictMono ij
  have ys : StrictMono Y := fun i j ij => (a i).ordered (a j) (f.strictMono ij)
  exact ⟨⟨X,xs⟩,⟨Y,ys⟩,fun i => (a i).later (w i).2.2⟩

theorem sparse {c : Chain u (7*n)} (code : ¬SelfMatch u n m) {P : Finset ℕ}
    (covered : ∀ i, i+1<7*n → i∉P → ¬Alone c i) :
    n + 24*c.k < m + 24*(7*n) + 120 + P.card := by
  let G (j : ℕ) := anchor j+3 ∉ c.faults ∧ anchor j ∉ P
  let H := (range n).filter G
  have h : H.card < m := by
    by_contra! b
    apply code
    apply regular_trace (c:=c) b
    intro j jH
    obtain ⟨v,z⟩ := mem_filter.mp jH
    have e := mem_range.mp v
    exact ⟨e,z.1,covered _ (by unfold anchor; omega) z.2⟩
  let B := (range n).filter fun j => ¬G j
  have hb : B.card ≤ (c.faults ∪ P.image (·+3)).card := by
    apply card_le_card_of_injOn (fun j => anchor j+3)
    · intro j hj
      have f := (mem_filter.mp hj).2
      by_cases a : anchor j+3 ∈ c.faults
      · exact mem_union_left _ a
      have w : anchor j ∈ P := by by_contra q; exact f ⟨a,q⟩
      exact mem_union_right _ (mem_image_of_mem _ w)
    · intro i _ j _ e
      change anchor i+3=anchor j+3 at e
      unfold anchor at e
      omega
  have d : H.card + B.card = n := (card_filter_add_card_filter_not G).trans (card_range n)
  have g := hb.trans (card_union_le _ _)
  have q : (P.image (·+3)).card ≤ P.card := card_image_le
  have t := c.fault_count
  omega

end Twins
