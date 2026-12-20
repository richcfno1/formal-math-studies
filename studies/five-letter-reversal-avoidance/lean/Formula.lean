import Transfer

namespace Reversal

abbrev Word := List (Fin 5)

def Starts (w : ℕ → Fin 5) (i : ℕ) (v : Word) : Prop :=
  ∀ j (hj : j < v.length), v[j] = w (i+j)

def Factor (w : ℕ → Fin 5) (v : Word) : Prop := ∃ i : ℕ, Starts w i v

/-- The images of x and the list of images of y₁,...,yₖ are nonempty.
Each reversed fragment is sought separately in the same infinite word. -/
def Occurs (w : ℕ → Fin 5) (k : ℕ) : Prop :=
  ∃ (v : Word) (ys : List Word), v ≠ [] ∧ ys.length = k ∧
    (∀ y ∈ ys, y ≠ [] ∧ Factor w y.reverse) ∧ Factor w (v ++ ys.flatten ++ v)

def FiveAvoidable (k : ℕ) : Prop := ∃ w : ℕ → Fin 5, ¬ Occurs w k

def Oriented (w : ℕ → Fin 5) : Prop :=
  ∀ i j : ℕ, w i = w (j+1) → w (i+1) = w j → False

theorem starts_append {w : ℕ → Fin 5} {i : ℕ} {u v : Word} :
    Starts w i (u ++ v) ↔ Starts w i u ∧ Starts w (i+u.length) v := by
  constructor
  · intro h
    constructor
    · intro j hj
      have t := h j (by simp; omega)
      rw [List.getElem_append_left hj] at t
      exact t
    intro j hj
    have t := h (u.length+j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at t
    simp only [Nat.add_sub_cancel_left,← Nat.add_assoc] at t
    exact t
  rintro ⟨hu,hv⟩ j hj
  by_cases h : j < u.length
  · rw [List.getElem_append_left h]
    exact hu j h
  rw [List.getElem_append_right (by omega),hv,show i+u.length+(j-u.length)=i+j by omega]

theorem singleton {w : ℕ → Fin 5} (ho : Oriented w)
    {i : ℕ} {v : Word} (hne : v ≠ []) (h : Starts w i v) (g : Factor w v.reverse) :
    v.length = 1 := by
  obtain ⟨j,hj⟩ := g
  have hv := List.length_pos_iff.mpr hne
  by_contra bad
  have r := hj (v.length-2) (by simp; omega)
  have s := hj (v.length-2+1) (by simp; omega)
  simp only [List.getElem_reverse,show v.length-1-(v.length-2)=1 by omega] at r
  rw [h] at r
  simp only [List.getElem_reverse,show v.length-1-(v.length-2+1)=0 by omega] at s
  rw [h,Nat.add_zero,
      ← Nat.add_assoc] at s
  exact ho i _ s r

theorem middle_length {w : ℕ → Fin 5} (ho : Oriented w) {i : ℕ}
    {ys : List Word} (h : Starts w i ys.flatten)
    (rev : ∀ y ∈ ys, y ≠ [] ∧ Factor w y.reverse) : ys.flatten.length = ys.length := by
  induction ys generalizing i with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatten_cons,starts_append] at h
    have hy := rev y (by simp)
    have len := singleton ho hy.1 h.1 hy.2
    have l := ih h.2 (fun z hz => rev z (by simp [hz]))
    simp [len,l,Nat.add_comm]

theorem avoidance {w : ℕ → Fin 5} {k : ℕ} (ho : Oriented w)
    (hg : GapFree w k) : ¬ Occurs w k := by
  rintro ⟨v,ys,hv,hlen,rev,i,h⟩
  rw [starts_append,starts_append] at h
  have mid := middle_length ho h.1.2 rev
  have pos := List.length_pos_iff.mpr hv
  rw [List.length_append,mid,hlen] at h
  apply hg i v.length pos
  intro j lo hi
  have a := h.1.1 (j-i) (by omega)
  have b := h.2 (j-i) (by omega)
  rw [show i+(j-i)=j by omega] at a
  rw [show i+(v.length+k)+(j-i)=j+(v.length+k) by omega] at b
  exact a.symm.trans b

end Reversal
