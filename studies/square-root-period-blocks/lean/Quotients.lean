import Continuant

namespace Center

noncomputable def nextQ (x : ℝ) := 1 / (x - ⌊x⌋)

noncomputable def digit (x : ℝ) (i : ℕ) := ⌊nextQ^[i] x⌋

/-- Direct Euclidean continued-fraction algorithm, with no step allowed
to invert a zero fractional part. -/
def path (x : ℝ) : List ℤ → ℝ → Prop
  | [], z => x=z
  | d :: w, z => ⌊x⌋=d ∧ x ≠ (d:ℝ) ∧ path (nextQ x) w z

theorem join {x z : ℝ} (v w : List ℤ) :
    path x (v++w) z ↔ ∃ y, path x v y ∧ path y w z := by
  induction v generalizing x with
  | nil => simp [path]
  | cons d v ih =>
    simp only [List.cons_append,path,ih]
    constructor
    · rintro ⟨hd,hx,y,hv,hw⟩
      exact ⟨y,⟨hd,hx,hv⟩,hw⟩
    · rintro ⟨y,⟨hd,hx,hv⟩,hw⟩
      exact ⟨hd,hx,y,hv,hw⟩

theorem path_value {x z : ℝ} {w : List ℤ} (h : path x w z) :
    nextQ^[w.length] x=z := by
  induction w generalizing x with
  | nil => exact h
  | cons d w ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    rw [path] at h
    exact ih h.2.2

theorem path_digit {x z : ℝ} {w : List ℤ} (h : path x w z)
    (i : ℕ) (hi : i < w.length) : digit x i=w[i] := by
  induction w generalizing i x with
  | nil => simp at hi
  | cons d w ih =>
    rw [path] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getElem_cons_succ]
      exact ih h.2.2 i (by simpa using hi)

theorem forever {x : ℝ} {w : List ℤ} (h : path x w x) (i : ℕ) :
    digit x (i+w.length)=digit x i := by
  unfold digit
  rw [Function.iterate_add_apply,path_value h]

theorem primitive {x : ℝ} {w : List ℤ} {d : ℤ} (h : path x (w++[d]) x)
    (hd : d ∉ w) (t : ℕ) (ht : 0 < t) (hl : t < (w++[d]).length) :
    ¬ ∀ i, digit x (i+t)=digit x i := by
  intro he
  have hw : t ≤ w.length := by simpa using hl
  have hi : w.length-t < w.length := by omega
  have h₁ := path_digit h (w.length-t) (by simp)
  have h₂ := path_digit h w.length (by simp)
  rw [List.getElem_append_left hi] at h₁
  rw [List.getElem_append_right le_rfl] at h₂
  simp only [Nat.sub_self,List.getElem_cons_zero] at h₂
  have hh := he (w.length-t)
  rw [Nat.sub_add_cancel hw,h₂,h₁] at hh
  exact hd (hh.symm ▸ List.getElem_mem hi)

noncomputable def expand : List ℤ → ℝ → ℝ
  | [], z => z
  | d :: w, z => d + 1 / expand w z

theorem expansion {w : List ℤ} (hw : good w) {z : ℝ} (hz : 1 < z) :
    1 < expand w z ∧ path (expand w z) w z := by
  induction w with
  | nil => exact ⟨hz,rfl⟩
  | cons d w ih =>
    unfold good at hw
    simp only [List.forall_mem_cons] at hw
    obtain ⟨hl,hp⟩ := ih hw.2
    have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hr : 0 < 1 / expand w z := by positivity
    have hs : 1 / expand w z < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hf : ⌊(d:ℝ)+1 / expand w z⌋=d := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    rw [expand,path]
    refine ⟨by linarith,hf,by linarith,?_⟩
    rw [nextQ,hf,add_sub_cancel_left,one_div_one_div]
    exact hp

theorem recovered {x z : ℝ} {w : List ℤ} (h : path x w z) : expand w z=x := by
  induction w generalizing x with
  | nil => exact Eq.symm h
  | cons d w ih =>
    rw [path] at h
    rw [expand,ih h.2.2,nextQ,h.1,one_div_one_div]
    ring

end Center
