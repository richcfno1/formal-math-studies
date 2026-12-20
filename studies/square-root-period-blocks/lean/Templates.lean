import Uniqueness

namespace Center

/-- The digits *after* the integer part match one full word,
and repeat with that period at every index. -/
def showsBlock (a D : ℤ) (p : List ℤ) :=
  ⌊Real.sqrt D⌋ = a ∧
  (∀ i (hi : i < p.length), digit (Real.sqrt D) (i+1)=p[i]) ∧
  ∀ i, digit (Real.sqrt D) (i+1+p.length)=digit (Real.sqrt D) (i+1)

/-- Exclude every strictly shorter period, including non-divisors. -/
def exactBlock (a D : ℤ) (p : List ℤ) :=
  showsBlock a D p ∧ ∀ t, 0<t → t<p.length →
    ¬ ∀ i, digit (Real.sqrt D) (i+1+t)=digit (Real.sqrt D) (i+1)

theorem digits_path {w : List ℤ} (hg : good w) (hl : 0 < w.length) (a D : ℤ) :
    showsBlock a D w ↔ (a:ℝ) < Real.sqrt D ∧ ⌊Real.sqrt D⌋=a ∧
    path (nextQ (Real.sqrt D)) w (nextQ (Real.sqrt D)) := by
  unfold showsBlock
  rw [loop_iff hg hl]
  have he (i j : ℕ) : digit (Real.sqrt D) (i+1+j)=digit (nextQ (Real.sqrt D)) (i+j) := by
    rw [show i+1+j=i+j+1 by omega];rfl
  constructor
  · rintro ⟨hf,hi,hp⟩
    have hne : Real.sqrt D ≠ (a:ℝ) := by
      have hh : 0 < ⌊nextQ (Real.sqrt D)⌋ := by
        change 0 < digit (Real.sqrt D) (0+1)
        rw [hi 0 hl]; exact hg _ (List.getElem_mem hl)
      intro hc
      rw [nextQ,hf,sub_eq_zero.mpr hc] at hh
      norm_num at hh
    have hge := (Int.floor_eq_iff.mp hf).1
    exact ⟨lt_of_le_of_ne hge (Ne.symm hne),hf,hi,fun i => (he i _).symm.trans (hp i)⟩
  · rintro ⟨_,hf,hi,hp⟩
    exact ⟨hf,hi,fun i => (he i _).trans (hp i)⟩

theorem shows_iff {w : List ℤ} (hw : good w) {a D : ℤ} (ha : 2 ≤ a) :
    showsBlock a D (period w a) ↔ occurs w a D := by
  have hg : good (period w a) := app_good (inner_good hw ha) (by simp [good];omega)
  exact digits_path hg (by rw [period_length];omega) _ _

theorem exact_of_absent {w : List ℤ} (hw : good w) {a D : ℤ} (ha : 2 ≤ a)
    (h : showsBlock a D (period w a)) (hd : 2*a ∉ inner w a) :
    exactBlock a D (period w a) := by
  have hp := ((shows_iff hw ha).mp h).2.2
  refine ⟨h,?_⟩
  intro t ht hl he
  apply primitive hp hd t ht hl
  intro i
  have hi := he i
  rw [show i+1+t=i+t+1 by omega] at hi
  exact hi

theorem non_square {w : List ℤ} (hw : good w) {a D : ℤ} (ha : 2 ≤ a)
    (h : showsBlock a D (period w a)) : 0 < D ∧ ¬ IsSquare D := by
  obtain ⟨hx,hf,_⟩ := (shows_iff hw ha).mp h
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  constructor
  · by_contra! hc
    rw [Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast hc)] at hx
    linarith
  · rintro ⟨y,rfl⟩
    have he : Real.sqrt ((y*y:ℤ):ℝ)= ((|y|:ℤ):ℝ) := by
      rw [Int.cast_mul,← sq,Real.sqrt_sq_eq_abs,Int.cast_abs]
    rw [he,Int.floor_intCast] at hf
    rw [he,hf] at hx
    exact lt_irrefl _ hx

theorem expansion_iff {w : List ℤ} (hw : good w) (hne : w ≠ []) {a D : ℤ} (ha : 2 ≤ a) :
    showsBlock a D (period w a) ↔ balance (mat w)=0 ∧
    ∃! n, a=initial (mat (wing w)) n ∧ D=radicand (mat (wing w)) n := by
  have h := (occurs_iff (d:=D-a^2) hw hne ha).trans (characterization hw hne ha)
  rw [show a^2+(D-a^2)=D by ring] at h
  rw [shows_iff hw ha,h]
  apply and_congr_right
  intro _
  apply existsUnique_congr
  intro n
  unfold radicand
  exact and_congr_right fun he => by rw [← he];omega

theorem copies_ne {v : List ℤ} (hne : v ≠ []) {k : ℕ} (hk : 0 < k) :
    copies v k ≠ [] := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [copies_step,hne]

theorem classify {v : List ℤ} (hv : good v) (hne : v ≠ []) {k : ℕ} (hk : 0 < k)
    {a D : ℤ} (ha : 2 ≤ a) :
    showsBlock a D (period (copies v k) a) ↔ balance (mat v)=0 ∧
    ∃! n, a=initial (mat (wing (copies v k))) n ∧ D=radicand (mat (wing (copies v k))) n := by
  rw [expansion_iff (copies_good hv k) (copies_ne hne hk) ha,repeat_iff hv hk]

end Center
