import Progression
import Quotients

namespace Center

theorem linear {w : List ℤ} (hw : good w) {z : ℝ} (hz : 1 < z) :
    expand w z * ((mat w).r*z+(mat w).s)=(mat w).p*z+(mat w).q := by
  induction w with
  | nil => simp [expand,mat,unitM]
  | cons d w ih =>
    have ht : good w := by intro x hx; exact hw x (by simp [hx])
    have hl := (expansion ht hz).1
    simp [expand,mat,mul,symbol]
    rw [add_mul,← ih ht]
    have hn : expand w z ≠ 0 := by linarith
    field_simp
    linear_combination (d:ℝ) * ih ht

theorem quadratic {w : List ℤ} (hw : good w) (hm : (mat w).r=(mat w).q) {a d : ℤ} (ha : 2 ≤ a)
    {x : ℝ} (hx : (a:ℝ) < x) (hs : x^2 = (a:ℝ)^2+d) :
    expand w (x+a) = 1/(x-a) ↔ residual (mat w) a d=0 := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hz : 1 < x+a := by linarith
  have hl := linear hw hz
  rw [hm] at hl
  let B := mat w
  have hn : (B.q:ℝ)*(x+a)+B.s ≠ 0 := by
    have hp : (0:ℝ) < B.p := by exact_mod_cast (bounds hw).1
    have hq : (0:ℝ) ≤ B.q := by exact_mod_cast (bounds hw).2.1
    intro hc
    change expand w (x+a) * (B.q*(x+a)+B.s)=B.p*(x+a)+B.q at hl
    rw [hc,mul_zero] at hl
    nlinarith
  have he : expand w (x+a) = ((B.p:ℝ)*(x+a)+B.q)/(B.q*(x+a)+B.s) :=
    (eq_div_iff hn).mpr hl
  rw [he,div_eq_div_iff hn (by linarith)]
  have hi : ((B.p:ℝ)*(x+a)+B.q)*(x-a)-1*(B.q*(x+a)+B.s)= (residual B a d:ℝ) := by
    unfold residual
    push_cast
    linear_combination (B.p:ℝ)*hs
  rw [← sub_eq_zero,hi]
  exact_mod_cast Iff.rfl

def occurs (w : List ℤ) (a D : ℤ) : Prop :=
  (a:ℝ) < Real.sqrt D ∧ ⌊Real.sqrt D⌋=a ∧
  path (nextQ (Real.sqrt D)) (period w a) (nextQ (Real.sqrt D))

theorem cycle_any {w : List ℤ} (hw : good w) (hm : (mat w).r=(mat w).q) {a d : ℤ} (ha : 2 ≤ a)
    {x : ℝ} (hx : (a:ℝ) < x) (hf : ⌊x⌋=a) (hs : x^2=(a:ℝ)^2+d) :
    path (nextQ x) (w++[2*a]) (nextQ x) ↔ residual (mat w) a d=0 := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have he : nextQ x = 1/(x-a) := by rw [nextQ,hf]
  have hp : path (x+a) [2*a] (nextQ x) := by
    have h₂ : ⌊x+(a:ℝ)⌋=2*a := by rw [Int.floor_add_intCast,hf]; ring
    rw [path,path]
    refine ⟨h₂,by push_cast; linarith,?_⟩
    rw [nextQ,h₂,he]
    push_cast
    ring
  rw [join,← quadratic hw hm ha hx hs]
  constructor
  · rintro ⟨y,hy,hy'⟩
    have he' : y=x+a := (recovered hy').symm.trans (recovered hp)
    rw [← he',recovered hy,he]
  · intro h
    have h' := (expansion hw (show 1 < x+a by linarith)).2
    rw [h,← he] at h'
    exact ⟨_,h',hp⟩

theorem cycle {w : List ℤ} (hw : good w) {a d : ℤ} (ha : 2 ≤ a)
    {x : ℝ} (hx : (a:ℝ) < x) (hf : ⌊x⌋=a) (hs : x^2=(a:ℝ)^2+d) :
    path (nextQ x) (period w a) (nextQ x) ↔ residual (mat (inner w a)) a d=0 :=
  cycle_any (inner_good hw ha) (symmetric w a) ha hx hf hs

theorem occurs_iff {w : List ℤ} (hw : good w) (hne : w ≠ []) {a d : ℤ} (ha : 2 ≤ a) :
    occurs w a (a^2+d) ↔ residual (mat (inner w a)) a d = 0 := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  constructor
  · rintro ⟨hx,hf,hp⟩
    have hd : 0 ≤ ((a^2+d:ℤ):ℝ) := by
      by_contra! hc
      rw [Real.sqrt_eq_zero_of_nonpos hc.le] at hx
      linarith
    have hs := Real.sq_sqrt hd
    push_cast at hs hx hf hp
    exact (cycle hw ha hx hf hs).mp hp
  · intro he
    have h := wing_valid hw hne
    have hm := he
    rw [mat_inner,balanced_iff h ha] at hm
    obtain ⟨hd,hd'⟩ := between h ha hm.2
    have hd₁ : (0:ℝ) < d := by exact_mod_cast hd
    have hd₂ : (d:ℝ) < 2*a+1 := by exact_mod_cast hd'
    unfold occurs
    push_cast
    have hx : (a:ℝ) < Real.sqrt ((a:ℝ)^2+d) := (Real.lt_sqrt (by linarith)).mpr (by linarith)
    have hf : ⌊Real.sqrt ((a:ℝ)^2+d)⌋=a :=
      Int.floor_eq_iff.mpr ⟨hx.le,(Real.sqrt_lt (by positivity) (by linarith)).mpr (by nlinarith)⟩
    exact ⟨hx,hf,(cycle hw ha hx hf (Real.sq_sqrt (by positivity))).mpr he⟩

end Center
