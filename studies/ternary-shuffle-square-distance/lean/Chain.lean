import Sync
namespace Twins

/-- The distinct pairs of runs met by a system of monotone twins. -/
structure Chain (u : ℕ → Bool) (r : ℕ) where
  k : ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ
  xy : ∀ i, i<k → x i ≤ y i
  yr : ∀ i, i<k → y i < r
  same : ∀ i, i<k → color u (x i) = color u (y i)
  xm : ∀ i j, i≤j → j<k → x i ≤ x j
  ym : ∀ i j, i≤j → j<k → y i ≤ y j
  strict : ∀ i j, i<j → j<k → x i + y i < x j + y j

variable {u : ℕ → Bool} {r i j t : ℕ}

def Chain.S (c : Chain u r) (i : ℕ) := c.x i + c.y i

theorem Chain.xr (c : Chain u r) (i : ℕ) (h : i<c.k) : c.x i < r :=
  (c.xy i h).trans_lt (c.yr i h)

theorem Chain.spacing (c : Chain u r) (ij : i<j) (h : j<c.k) : c.S i + 2 ≤ c.S j := by
  have a := c.xm i j ij.le h
  have b := c.ym i j ij.le h
  have d := c.strict i j ij h
  have e := c.same i (by omega)
  have f := c.same j h
  have x : c.x i = c.x j → c.y i + 1 ≠ c.y j := by
    intro p q
    rw [←p,←q,e] at f
    exact adj_color _ _ f.symm
  have y : c.y i = c.y j → c.x i + 1 ≠ c.x j := by
    intro p q
    rw [←p,←q,←e] at f
    exact adj_color _ _ f
  unfold Chain.S
  omega

theorem Chain.lower (c : Chain u r) {i : ℕ} (h : i<c.k) : 2*i ≤ c.S i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a := ih (by omega)
    have d := c.spacing (Nat.lt_succ_self i) h
    change c.S i + 2 ≤ c.S (i+1) at d
    omega

theorem Chain.size (c : Chain u r) : c.k ≤ r := by
  by_contra! h
  have a := c.xr r h
  have b := c.yr r h
  have g := c.lower h
  unfold Chain.S at g
  omega

/-- Two transitions on either side of the central edge use the minimum spacing. -/
def Regular (c : Chain u r) (p m : ℕ) :=
  m + 4 < c.k ∧ c.x (m+2) = anchor p ∧ ∀ i, m≤i → i<m+4 → c.S (i+1) = c.S i + 2

theorem Regular.identify {c : Chain u r} {p m : ℕ} (h : Regular c p m) :
    slot u (c.x (m+2)) = slot u (c.y (m+2)) := by
  obtain ⟨g,a,f⟩ := h
  have b : (slot u (c.x (m+2))).val%7=3 := by rw [slot_mod,a]; unfold anchor; omega
  apply sync _ _ b
  · apply forward (c.same _ (by omega)) (c.xm _ (m+3) (by omega) (by omega))
      (c.ym _ (m+3) (by omega) (by omega)) (f (m+2) (by omega) (by omega))
    apply forward (c.same _ (by omega)) (c.xm _ (m+4) (by omega) (by omega))
      (c.ym _ (m+4) (by omega) (by omega)) (f (m+3) (by omega) (by omega))
    rw [live,beq_iff_eq]
    exact c.same _ g
  · apply backward (c.same _ (by omega)) (c.xm (m+1) _ (by omega) (by omega))
      (c.ym (m+1) _ (by omega) (by omega)) (f (m+1) (by omega) (by omega))
    apply backward (c.same _ (by omega)) (c.xm m _ (by omega) (by omega))
      (c.ym m _ (by omega) (by omega)) (f m (by omega) (by omega))
    rw [live,beq_iff_eq]
    exact c.same _ (by omega)

theorem Regular.next {c : Chain u r} {p m : ℕ} (h : Regular c p m) :
    c.x (m+2)<c.x (m+3) ∧ c.y (m+2)<c.y (m+3) := by
  have a := h.identify
  obtain ⟨g,b,f⟩ := h
  have e := f (m+2) (by omega) (by omega)
  change c.S (m+3)=c.S (m+2)+2 at e
  unfold Chain.S at e
  have x := c.xm (m+2) (m+3) (by omega) (by omega)
  have y := c.ym (m+2) (m+3) (by omega) (by omega)
  have d := c.same (m+2) (by omega)
  have l := c.same (m+3) (by omega)
  constructor
  · by_contra! t
    rw [show c.x (m+3)=c.x (m+2) by omega,show c.y (m+3)=c.y (m+2)+2 by omega,d] at l
    exact anchor_stop (anchor_eq b a).1 l.symm
  · by_contra! t
    rw [show c.y (m+3)=c.y (m+2) by omega,show c.x (m+3)=c.x (m+2)+2 by omega,←d] at l
    exact anchor_stop b l

theorem Regular.prev {c : Chain u r} {p m : ℕ} (h : Regular c p m) :
    c.x (m+1)<c.x (m+2) ∧ c.y (m+1)<c.y (m+2) := by
  have a := h.identify
  obtain ⟨g,b,f⟩ := h
  have e : c.S (m+2)=c.S (m+1)+2 := f (m+1) (by omega) (by omega)
  unfold Chain.S at e
  have x := c.xm (m+1) (m+2) (by omega) (by omega)
  have y := c.ym (m+1) (m+2) (by omega) (by omega)
  have d := c.same (m+2) (by omega)
  have l := c.same (m+1) (by omega)
  constructor
  · by_contra! t
    have ey : c.y (m+2)=c.y (m+1)+2 := by omega
    rw [show c.x (m+1)=c.x (m+2) by omega,d,ey] at l
    exact anchor_before (ey.symm.trans (anchor_eq b a).1) l
  · by_contra! t
    have ex : c.x (m+2)=c.x (m+1)+2 := by omega
    rw [show c.y (m+1)=c.y (m+2) by omega,←d,ex] at l
    exact anchor_before (ex.symm.trans b) l.symm

theorem Regular.isolated {c : Chain u r} {p m : ℕ} (h : Regular c p m)
    (e : c.x (m+2) = c.y (m+2)) (i : ℕ) (g : i<c.k) :
    c.x i = anchor p ↔ c.y i = anchor p := by
  have l := h.prev
  have t := h.next
  have d := h.1
  have a := h.2.1
  rcases lt_trichotomy i (m+2) with b|b|b
  · have := c.ym i (m+1) (by omega) (by omega)
    have := c.xy i g
    omega
  · rw [b,e]
  · have := c.xm (m+3) i (by omega) g
    have := c.xy i g
    omega

end Twins
