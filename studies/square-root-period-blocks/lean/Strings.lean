import Templates

namespace Center

/-- The quadratic families of §1 with positive slopes, strict error
bound, and shortest period. The number k counts repetitions on one side. -/
def family (v : List ℤ) :=
  ∀ k : ℕ, 0 < k → ∃ p c g h : ℤ, 0 < p ∧ 0 < g ∧
    ∀ n : ℕ, let a := p*n+c; let d := g*n+h
             2 ≤ a ∧ 0 < d ∧ d < 2*a ∧ 0 < a^2+d ∧ ¬ IsSquare (a^2+d) ∧
             exactBlock a (a^2+d) (period (copies v k) a)

theorem limit_word (w : List ℤ) : ∃ B : ℤ, 0 ≤ B ∧ ∀ d ∈ w, d ≤ B := by
  induction w with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons d w ih =>
    obtain ⟨B,hB,hh⟩ := ih
    refine ⟨max d B,by omega,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · omega
    · have := hh x he; omega

theorem absent {w : List ℤ} {a : ℤ} (ha : 2 ≤ a)
    (h : ∀ d ∈ w, d < a) : 2*a ∉ inner w a := by
  have h₂ : 2*a ∉ w := by intro he; have := h _ he;omega
  simp [inner,wing,h₂]
  omega

theorem make {w : List ℤ} (hw : good w) (hne : w ≠ [])
    (hb : balance (mat w)=0) :
    ∃ p c g h : ℤ, 0 < p ∧ 0 < g ∧
    ∀ n : ℕ, let a := p*n+c; let d := g*n+h
             2 ≤ a ∧ 0 < d ∧ d < 2*a ∧ 0 < a^2+d ∧ ¬ IsSquare (a^2+d) ∧
             exactBlock a (a^2+d) (period w a) := by
  obtain ⟨B,hB,hwB⟩ := limit_word w
  let A := mat (wing w)
  have hv : valid A := wing_valid hw hne
  have hr := hv.2.1
  have hrp := hv.1
  have hs := hv.2.2.2.1
  have hc : A.p+A.r=2*A.q := (wing_condition w).mpr hb
  let t := B+|start A|+A.p+2
  refine ⟨A.p,initial A t,2*A.r,delta A t,by omega,by omega,?_⟩
  intro n
  dsimp only
  rw [show A.p*n+initial A t=initial A (t+n) by unfold initial; ring,
    show 2*A.r*n+delta A t=delta A (t+n) by unfold delta; ring]
  let a := initial A (t+n)
  let d := delta A (t+n)
  have ht : 0 ≤ t := by unfold t; have := abs_nonneg (start A);omega
  have hn : (0:ℤ) ≤ n := Int.natCast_nonneg _
  have hl : B+A.p+2 ≤ a := by
    have hh : t+start A ≥ B+A.p+2 := by unfold t; have := neg_le_abs (start A);omega
    change B+A.p+2 ≤ A.p*(t+n)+start A
    nlinarith
  have ha : 2 ≤ a := by omega
  have he : d*A.p=2*a*A.r+2*A.s-A.r := constructed hv hc _
  have hd := (between hv ha he).1
  have hd' : d < 2*a := by by_contra! h; nlinarith
  have hsh : showsBlock a (a^2+d) (period w a) := by
    rw [shows_iff hw ha, occurs_iff hw hne ha, mat_inner, balanced_iff hv ha]
    exact ⟨hc,he⟩
  have hnq := non_square hw ha hsh
  have hno := absent (w:=w) ha (by intro x hx; have := hwB x hx;omega)
  exact ⟨ha,hd,hd',hnq.1,hnq.2,exact_of_absent hw ha hsh hno⟩

theorem family_iff {v : List ℤ} (hv : good v) (hne : v ≠ []) :
    family v ↔ balance (mat v)=0 := by
  constructor
  · intro h
    obtain ⟨p,c,g,d,_,_,hh⟩ := h 2 (by decide)
    have he := hh 0
    exact ((classify hv hne (by decide : 0 < 2) he.1).mp he.2.2.2.2.2.1).1
  · intro h k hk
    exact make (copies_good hv k) (copies_ne hne hk) ((repeat_iff hv hk).mpr h)

theorem singleton {u : ℤ} (hu : 0 < u) : family [u] ↔ u=2 := by
  rw [family_iff (by simp [good,hu]) (by simp)]
  simp [balance,mat,mul,unitM,symbol]
  omega

theorem pair {u v : ℤ} (hu : 0 < u) (hv : 0 < v) : family [u,v] ↔ u=2 ∧ v=2 := by
  rw [family_iff (by simp [good,hu,hv]) (by simp)]
  simp [balance,mat,mul,unitM,symbol]
  constructor
  · intro h
    have hl : 2 ≤ u := by
      by_contra! hc
      have : u=1 := by omega
      nlinarith
    have hr : 2 ≤ v := by
      by_contra! hc
      have : v=1 := by omega
      nlinarith
    constructor <;> nlinarith
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem mixed_family {m : ℤ} (hm : 0 < m) : family [1,m,2*m+1] :=
  (family_iff (by simp [good,hm];omega) (by simp)).mpr (mixed m)

def conjecture :=
  ∀ v : List ℤ, good v → v ≠ [] → family v → ∀ x ∈ v, x=2

theorem refutation : ¬ conjecture := by
  intro h
  have he := h [1,1,3] (by simp [good]) (by simp) (mixed_family (by decide : (0:ℤ) < 1))
    3 (by simp)
  omega

theorem small_case : exactBlock 38 1487 [1,1,3,1,1,3,1,37,1,3,1,1,3,1,1,76] := by
  let w : List ℤ := [1,1,3,1,1,3]
  have hw : good w := by simp [w,good]
  have ha : (2:ℤ) ≤ 38 := by decide
  change exactBlock 38 1487 (period w 38)
  apply exact_of_absent hw ha _ (by decide +kernel)
  rw [shows_iff hw ha]
  change occurs w 38 (38^2+43)
  rw [occurs_iff hw (by decide) ha]
  decide +kernel

end Center
