import Family
import Minimum

namespace Avoid

def Graph.Connected {V E : Type} (G : Graph V E) : Prop :=
  ∀ u v, ∃ (m : ℕ) (f : ℕ → V), f 0 = u ∧ f m = v ∧ ∀ t < m, G.Adj (f t) (f (t+1))

theorem Doubly.connected {V E : Type} {G : Graph V E} {m : ℕ} (h : Doubly G m) :
    G.Connected := by
  intro u v
  obtain ⟨f,_,hf,_,_⟩ := h u
  obtain ⟨t,ht,hv⟩ := hf.visits v
  exact ⟨t,f,hf.first,hv,fun r hr => hf.step _ (by omega)⟩

/-- Global minimality by edge count among all doubly Eulerian graphs of order n. -/
def Least (n m : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E),
    Fintype.card V = n → Doubly G (Fintype.card E) → m ≤ Fintype.card E

def Witness (n : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Graph V E),
    Fintype.card V = n ∧ Fintype.card E = n+2 ∧ G.Connected ∧ ¬ G.Bipartite ∧
      Doubly G (Fintype.card E) ∧ Least n (Fintype.card E)

def conjecture : Prop := ∀ n : ℕ, 14 ≤ n → Even n → Witness n

theorem optimum (n : ℕ) (h : 0 < n) : Least n (n+2) := by
  intro V E vt et G eq doubly
  have : Nonempty V := Fintype.card_pos_iff.mp (eq.symm ▸ h)
  rw [← eq]
  exact lower doubly

namespace Lengths

variable {C : Lengths}

theorem same_color {c : C.V → Bool} (hc : ∀ a b, C.graph.Adj a b → c a ≠ c b)
    (i : I) (r : ℕ) (hr : 2*r ≤ C.l i) :
    c (C.point i (2*r)) = c (.inl false) := by
  induction r with
  | zero => rw [Nat.mul_zero,left]
  | succ r ih =>
    have a := hc _ _ (step (i := i) (x := 2*r) (by omega))
    have b := hc _ _ (step (i := i) (x := 2*r+1) (by omega))
    rw [show 2*(r+1) = 2*r+1+1 by omega,← ih (by omega)]
    have same : ∀ x y z : Bool, x ≠ y → y ≠ z → z = x := by decide
    exact same _ _ _ a b

theorem not_two_color (h : C.Range) (even : ∃ r, C.l 0 = 2*r) :
    ¬ C.graph.Bipartite := by
  rintro ⟨c,hc⟩
  obtain ⟨a,ha⟩ := even
  obtain ⟨b,hb⟩ := h.odd
  have first := same_color hc 0 a ha.ge
  have second := same_color hc 1 b (by omega)
  rw [← ha,right] at first
  have diff := hc _ _ (step (i := 1) (x := 2*b) (by omega))
  rw [← hb,right,first] at diff
  exact diff second

theorem family (h : C.Range) (even : ∃ r, C.l 0 = 2*r) :
    Witness (Fintype.card C.V) := by
  have pos : 0 < Fintype.card C.V := Fintype.card_pos
  have tours := two_tours h
  have eq := C.edges
  have order := C.order
  refine ⟨C.V,C.E,inferInstance,inferInstance,C.graph,rfl,by omega,tours.connected,not_two_color h even,
    by rw [eq]; exact tours,?_⟩
  rw [eq,← order]
  exact optimum _ pos

def model (k : ℕ) (h : 5 ≤ k) : Lengths where
  l := ![2,5,k-1,k]
  ok := by
    intro i
    fin_cases i <;> simp <;> omega

theorem model_range (k : ℕ) (h : 5 ≤ k) : (model k h).Range := by
  constructor <;> simp [model]
  · exact ⟨2,rfl⟩
  all_goals omega

theorem exists_even (k : ℕ) (h : 5 ≤ k) : Witness (2*k+4) := by
  have eq := (model k h).order
  simp [size,model] at eq
  have he : Fintype.card (model k h).V = 2*k+4 := by
    simp only [model]
    omega
  rw [← he]
  exact family (model_range k h) ⟨1,rfl⟩

end Lengths

theorem main : conjecture := by
  rintro n hn ⟨j,hj⟩
  rw [show n = 2*(j-2)+4 by omega]
  exact Lengths.exists_even _ (by omega)

end Avoid
