import Reduction
import Eliminate

/-! A fixed 27-row symbolic formula for every number of levels. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


def windows (o : Data n) (d : Rule n) : Fin 11 → Clause
  | 0 => ⟨0,0,o.hi-o.lo,0⟩
  | 1 => ⟨-1,0,0,0⟩
  | 2 => ⟨1,0,o.X d,0⟩
  | 3 => ⟨0,-1,0,0⟩
  | 4 => ⟨0,1,o.Y d,0⟩
  | 5 => ⟨-1,0,o.hi+o.E d-total o.r,0⟩
  | 6 => ⟨1,0,total o.r-o.lo,0⟩
  | 7 => ⟨0,-1,o.hi+o.G d-total o.s,0⟩
  | 8 => ⟨0,1,total o.s-o.lo,0⟩
  | 9 => ⟨-1,1,total o.s-total o.r+o.E d,0⟩
  | 10 => ⟨1,-1,total o.r-total o.s+o.G d,0⟩

def slope (a b : Bool) : ℝ := pick a 1 + pick b 1 - 1

def contrasts (o : Data n) (d : Rule n) (m : Mask × Mask) : Clause :=
  ⟨slope m.1.1 m.2.1, slope m.1.2 m.2.2,
    -1-intercept o d o.R o.S m.1-intercept o d o.r o.s m.2,1⟩

abbrev Rows := Fin 11 ⊕ (Mask × Mask)

def system (o : Data n) (d : Rule n) : Rows → Clause := Sum.elim (windows o d) (contrasts o d)

def lower (o : Data n) (d : Rule n) : ℝ := bound (elim (elim (system o d)))

def upper (o : Data n) (d : Rule n) : ℝ := 1 - lower o.flip (rev d)

variable {o : Data n} {w : Law n} {d : Rule n} {x y f z : ℝ}

theorem windows_iff : Sat (windows o d) x y z ↔ Window o d x y := by
  constructor
  · intro h
    have hw := And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (And.intro (h 3)
      (And.intro (h 4) (And.intro (h 5) (And.intro (h 6) (And.intro (h 7)
        (And.intro (h 8) (And.intro (h 9) (h 10))))))))))
    simp only [windows] at hw
    constructor <;> linarith
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_⟩ i
    fin_cases i <;> simp [windows] <;> linarith

theorem slope_eq (a b : Bool) (x : ℝ) :
    x * slope a b = pick a x + pick b x - x := by
  cases a <;> cases b <;> simp [slope,pick]

theorem contrasts_iff : Sat (contrasts o d) x y z ↔ frontier o d x y ≤ z := by
  have he (a b : Mask) :
      x * (contrasts o d (a,b)).a + y * (contrasts o d (a,b)).b ≤
        (contrasts o d (a,b)).c + z * (contrasts o d (a,b)).t ↔
      1-x-y + (intercept o d o.R o.S a + shift a x y) +
        (intercept o d o.r o.s b + shift b x y) ≤ z := by
    simp only [contrasts,slope_eq,shift]
    constructor <;> intro <;> linarith
  constructor
  · intro h
    obtain ⟨a,ha⟩ := peak_eq (fun m => intercept o d o.R o.S m + shift m x y)
    obtain ⟨b,hb⟩ := peak_eq (fun m => intercept o d o.r o.s m + shift m x y)
    unfold frontier envelope
    rw [ha,hb]
    exact (he a b).mp (h (a,b))
  · rintro h ⟨a,b⟩
    exact (he a b).mpr ((add_le_add (add_le_add le_rfl (le_peak
      (fun m => intercept o d o.R o.S m + shift m x y) a)) (le_peak
      (fun m => intercept o d o.r o.s m + shift m x y) b)).trans h)

theorem system_iff : Sat (system o d) x y z ↔ Window o d x y ∧ frontier o d x y ≤ z := by
  rw [← windows_iff (z := z),← contrasts_iff]
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
  · rintro ⟨h,g⟩ (i|j)
    · exact h i
    · exact g j

theorem mon_system (o : Data n) (d : Rule n) : Mon (system o d) := by
  rintro (i|j)
  · fin_cases i <;> simp [system,windows]
  · exact zero_le_one

theorem threshold (ho : Valid o) (hf : ∃ w, Fits o w) (hd : ValidRule d) :
    lower o d ≤ z ↔ ∃ w, Fits o w ∧ cost d w ≤ z := by
  obtain ⟨w,h⟩ := hf
  have he (z : ℝ) : (∃ x y, Sat (system o d) x y z) ↔
      ∃ w, Fits o w ∧ cost d w ≤ z := by
    simp only [system_iff,frontier_iff ho hd]
  have hs : ∃ x y z, Sat (system o d) x y z := by
    obtain ⟨x,y,hxy⟩ := (he _).mpr ⟨w,h,le_rfl⟩
    exact ⟨x,y,_,hxy⟩
  rw [lower,projection_iff (mon_system o d) hs,he]
  exact and_iff_right_of_imp (by rintro ⟨_,hh,hz⟩; exact (hh.cost_nn d).trans hz)

theorem attain_lower (ho : Valid o) (hf : ∃ w, Fits o w) (hd : ValidRule d) :
    ∃ w, Fits o w ∧ cost d w = lower o d := by
  obtain ⟨w,h,hl⟩ := (threshold ho hf hd).mp le_rfl
  exact ⟨w,h,le_antisymm hl ((threshold ho hf hd).mpr ⟨w,h,le_rfl⟩)⟩

theorem attain_upper (ho : Valid o) (hf : ∃ w, Fits o w) (hd : ValidRule d) :
    ∃ w, Fits o w ∧ cost d w = upper o d := by
  obtain ⟨w,h⟩ := hf
  have he := rev_rev hd
  obtain ⟨v,hv,hl⟩ := attain_lower ho.flip ⟨_,h.flip⟩ hd.reverse
  have hc := hv.cost_flip ho.flip hd.reverse
  rw [he,hl] at hc
  exact ⟨v.flip,hv.flip,by unfold upper; linarith⟩

theorem Fits.bounds (h : Fits o w) (ho : Valid o) (hd : ValidRule d) :
    IV.lower o d ≤ cost d w ∧ cost d w ≤ upper o d := by
  have hl := (threshold ho.flip ⟨_,h.flip⟩ hd.reverse).mpr ⟨_,h.flip,le_rfl⟩
  exact ⟨(threshold ho ⟨_,h⟩ hd).mpr ⟨_,h,le_rfl⟩,by unfold upper; linarith [h.cost_flip ho hd]⟩

end IV
