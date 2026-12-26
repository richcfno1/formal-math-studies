import Histogram

namespace DiskMetric

def visible (B : ℕ) (l : List ℕ) := l.filter (· < B)
def Rising (l : List ℕ) := l.Pairwise (· < ·)

def SplitAt (f g : Series) (d : ℤ) :=
  (∀ e, e < d → f e = g e) ∧ (f d + 2 = g d ∨ g d + 2 = f d)

variable {a b B : ℕ} {l k : List ℕ} {d : ℤ} {f g : Series}

theorem reversed (l : List ℕ) : mass l.reverse = mass l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.reverse_cons,mass_append,ih,mass_step]

theorem negative (l : List ℕ) (hd : d < 0) : mass l d = 0 := by
  induction l generalizing d with
  | nil => exact ite_eq_right (by omega : d ≠ 0)
  | cons a l ih =>
    rw [mass_step]
    unfold layer
    simp only [ih (d := d) hd,ih (d := d-a) (by omega),ih (d := d-2*a) (by omega),
      ih (d := d-a-a) (by omega),ih (d := d-a-2*a) (by omega),
      ih (d := d-2*a-a) (by omega),ih (d := d-2*a-2*a) (by omega),add_zero]

theorem before_head (l : List ℕ) (h : d < a) : mass (a::l) d = mass l d := by
  rw [mass_step]
  unfold layer
  simp only [negative l (d := d-a) (by omega),negative l (d := d-2*a) (by omega),
    negative l (d := d-a-a) (by omega),negative l (d := d-a-2*a) (by omega),
    negative l (d := d-2*a-a) (by omega),negative l (d := d-2*a-2*a) (by omega),add_zero]

theorem before_all (h : ∀ a ∈ l, d < (a:ℤ)) : mass l d = atom d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [before_head _ (h _ List.mem_cons_self)]
    exact ih fun b hb => h _ (List.mem_cons_of_mem _ hb)

theorem initial (h : Positive l) : mass l 0 = 1 := by
  rw [before_all (fun a ha => by have := h a ha; omega)]
  rfl

theorem onset (ha : 0 < a) (hl : ∀ x ∈ l, a < x) : mass (a::l) a = 2 := by
  have h₀ : mass l 0 = 1 := initial fun x hx => ha.trans (hl x hx)
  have h₁ : mass l a = 0 := by
    rw [before_all (fun x hx => by have := hl x hx; omega)]
    exact ite_eq_right (by omega : (a:ℤ) ≠ 0)
  rw [mass_step]
  unfold layer
  simp only [h₁,sub_self,h₀,negative l (d := (a:ℤ)-2*a) (by omega),
    negative l (d := 0-a) (by omega),negative l (d := 0-2*a) (by omega),
    negative l (d := (a:ℤ)-2*a-a) (by omega),negative l (d := (a:ℤ)-2*a-2*a) (by omega)]


theorem cutoff (l : List ℕ) (hd : d < B) : mass l d = mass (visible B l) d := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a < B
    · rw [show visible B (a::l) = a :: visible B l by simp [visible,ha],mass_step,mass_step]
      unfold layer
      simp only [ih (d := d) hd,ih (d := d-a) (by omega),ih (d := d-2*a) (by omega),
        ih (d := d-a-a) (by omega),ih (d := d-a-2*a) (by omega),
        ih (d := d-2*a-a) (by omega),ih (d := d-2*a-2*a) (by omega)]
    · rw [show visible B (a::l) = visible B l by simp [visible,ha],
        before_head _ (by omega),ih hd]

theorem layer_split (ha : 0 < a) (h : SplitAt f g d) :
    SplitAt (layer a f) (layer a g) d := by
  unfold SplitAt layer
  constructor
  · intro e he
    rw [h.1 _ he,h.1 (e-a) (by omega),h.1 (e-2*a) (by omega)]
  · rw [h.1 (d-a) (by omega),h.1 (d-2*a) (by omega)]
    have := h.2
    omega

end DiskMetric
