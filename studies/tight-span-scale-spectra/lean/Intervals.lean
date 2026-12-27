import Routes

namespace SpanScale
noncomputable section
open Finset

def clip (a b : Form) : Form :=
  if 0 < a.2 then (b.1,min b.2 (-a.1/a.2))
  else if a.2 < 0 then (max b.1 (-a.1/a.2),b.2)
  else if a.1 ≤ 0 then b else (1,0)

def inside (b : Form) (t : ℝ) := b.1 ≤ t ∧ t ≤ b.2

theorem clip_ok (a b : Form) (t : ℝ) :
    inside (clip a b) t ↔ value a t ≤ 0 ∧ inside b t := by
  unfold clip inside value
  split
  next h =>
    simp only [le_min_iff,le_div_iff₀ h]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨by linarith,h1,h2⟩
    rintro ⟨h3,h1,h2⟩
    exact ⟨h1,h2,by linarith⟩
  next h =>
    split
    next g =>
      simp only [max_le_iff,div_le_iff_of_neg g]
      constructor
      · rintro ⟨⟨h1,h3⟩,h2⟩
        exact ⟨by linarith,h1,h2⟩
      rintro ⟨h3,h1,h2⟩
      exact ⟨⟨h1,by linarith⟩,h2⟩
    next g =>
      have h0 : a.2 = 0 := by linarith
      split
      next h1 => simp [h0,h1]
      next h1 =>
        simp only [h0,mul_zero,add_zero,h1,false_and,iff_false]
        rintro ⟨h2,h3⟩
        linarith

def window (b : Form) : List Form → Form
  | [] => b
  | a :: l => clip a (window b l)

theorem window_ok (b : Form) (l : List Form) (t : ℝ) :
    inside (window b l) t ↔ inside b t ∧ ∀ a ∈ l, value a t ≤ 0 := by
  induction l with
  | nil => simp [window]
  | cons a l ih =>
    simp only [window,clip_ok,ih,List.forall_mem_cons]
    exact and_left_comm

variable {X Y : Type} {D : MatrixOn X} {d : MatrixOn Y}

def pencil (D : MatrixOn X) (d : MatrixOn Y) (x : Pin Y → X) (i j : Pin Y) : Form :=
  (D (x i) (x (mate j)) - D (x j) (x (mate j)),
    d j.1.1 j.1.2 - d (src i) (src (mate j)))

theorem pencil_ok (D : MatrixOn X) (d : MatrixOn Y) (x : Pin Y → X)
    (t : ℝ) (i j : Pin Y) :
    value (pencil D d x i j) t = gain D (scaled d t) (scaled d t) x i j := by
  simp only [value,pencil,gain,scaled,need,offset,mul_sub]
  linarith

variable [Fintype Y] [Nonempty Y]

def component (D : MatrixOn X) (d : MatrixOn Y) (R : ℝ) (x : Pin Y → X) : Form :=
  window (0,R) (cuts (pencil D d x)).toList

theorem component_test (hd : Law D) (hy : Law d) (R t : ℝ) (x : Pin Y → X) :
    inside (component D d R x) t ↔
      0 ≤ t ∧ t ≤ R ∧ Feasible D (scaled d t) (scaled d t) x := by
  rw [component,window_ok]
  simp only [mem_toList,inside]
  rw [← finite_test _ _ (pencil_ok D d x t)]
  constructor
  · rintro ⟨⟨ht,hr⟩,h⟩
    exact ⟨ht,hr,(dual hd (scale_law hy ht)).mpr h⟩
  · rintro ⟨ht,hr,h⟩
    exact ⟨⟨ht,hr⟩,(dual hd (scale_law hy ht)).mp h⟩

theorem spectrum_window [Fintype X] (hd : Law D) (hy : Law d) (R t : ℝ) :
    (0 ≤ t ∧ t ≤ R ∧ Embeds D d t) ↔ ∃ x, inside (component D d R x) t := by
  simp only [component_test hd hy,Embeds]
  constructor
  · rintro ⟨ht,hr,h⟩
    obtain ⟨x,hx⟩ := pin_necessity hd h
    exact ⟨x,ht,hr,hx⟩
  · rintro ⟨x,ht,hr,h⟩
    exact ⟨ht,hr,(pin_test hd (scale_law hy ht)).mpr ⟨x,h⟩⟩

end
end SpanScale
