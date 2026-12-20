import Contraction

noncomputable section
namespace SQ
open Finset
abbrev Test := Word → ℝ
def neg (u : Word) : Word := fun j => !(u j)
def tail (u : Word) (a : ℕ) : Word := fun j => u (a+j)

structure Local (P : Test) (l : ℕ) : Prop where
  unit (u : Word) : P u ∈ Set.Icc 0 1
  localize {u v : Word} : (∀ j, j < l → u j = v j) → P u = P v

def swap (P : Test) : Test := fun u => P (neg u)

theorem Local.swap_local {P : Test} {l : ℕ} (h : Local P l) : Local (swap P) l :=
  ⟨fun _ => h.unit _,fun e => h.localize fun j hj => congrArg Bool.not (e j hj)⟩

def avg (P : Test) (w : Word) (r : ℕ) :=
  (P (tail w r) + swap P (tail w r))/2

theorem Local.avg_unit {P : Test} {l : ℕ} (h : Local P l) (w : Word) (r : ℕ) :
    avg P w r ∈ Set.Icc 0 1 := by
  have ⟨a,b⟩ := h.unit (tail w r)
  have ⟨c,d⟩ := h.swap_local.unit (tail w r)
  unfold avg
  constructor <;> linarith

theorem avg_swap (P : Test) (w : Word) (r : ℕ) : avg (swap P) w r = avg P w r := by
  have e : swap (swap P) = P := by
    funext u
    unfold swap
    apply congrArg P
    funext j
    simp [neg]
  rw [avg,avg,e,add_comm]

def slope (P : Test) (w : Word) (r : ℕ) :=
  sgn (t r) * ((P w - swap P w)/2)

theorem Local.slope_bound {P : Test} {l : ℕ} (h : Local P l) (w : Word) (r : ℕ) :
    |slope P w r| ≤ 1 := by
  have ⟨a,b⟩ := h.unit w
  have ⟨c,d⟩ := h.swap_local.unit w
  unfold slope sgn
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem read_value (P : Test) (w : Word) (a b r : ℕ) :
    P (fun j => w (r+j) ^^ t a ^^ t b) - avg P w r = slope P (tail w r) a * f b := by
  have e : (fun j => w (r+j) ^^ t a ^^ t b) =
      if t a = t b then tail w r else neg (tail w r) := by
    funext j
    cases t a <;> cases t b <;> simp [tail,neg]
  rw [e]
  unfold avg slope swap f sgn
  cases t a <;> cases t b <;> simp <;> ring

variable {P : Test} {w : Word} {M q l : ℕ} {R : ℕ → ℕ}

theorem Profile.exact_row (hw : Profile w M q R) (h : Local P l)
    (r n : ℕ) (hr : R (r+l) = R r) :
    P (tail w (M*n+r)) - avg P w r = slope P (tail w r) (R r) * f (q*n+R r) := by
  rw [← read_value,sub_left_inj]
  apply h.localize
  intro j hj
  have he : R (r+j) = R r :=
    le_antisymm ((hw.mono (Nat.add_le_add_left hj.le _)).trans hr.le)
      (hw.mono (Nat.le_add_right _ _))
  rw [tail,add_assoc,hw.formula,he]

theorem unit_gap {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : |a-b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem Profile.row_bound (hw : Profile w M q R) (h : Local P l)
    (p r D B : ℕ) {U : ℝ} (hu : 0 ≤ U)
    (H : ∀ d, |∑ i ∈ range B, f (q*p*i+d)| ≤ U) :
    |∑ i ∈ range B, (P (tail w (M*(p*i+D)+r)) - avg P w r)| ≤
      U + ↑(R (r+l)-R r) * (B:ℝ) := by
  by_cases e : R (r+l) = R r
  · simp only [hw.exact_row h r _ e,← mul_sum,mul_add q,
      add_assoc (q*(p*_)),abs_mul,e,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
    have hc := H (q*D+R r)
    simp only [mul_assoc] at hc
    exact (mul_le_mul_of_nonneg_right (h.slope_bound _ _) (abs_nonneg _)).trans
      (by rw [one_mul]; exact hc)
  · have u := hw.mono (Nat.le_add_right r l)
    have v : (1:ℝ) ≤ ↑(R (r+l)-R r) := by exact_mod_cast (by omega : 1 ≤ R (r+l)-R r)
    exact (abs_sum (H:=fun i => P (tail w (M*(p*i+D)+r)) - avg P w r)
      (fun _ => unit_gap (h.unit _) (h.avg_unit _ _)) B).trans
      ((mul_le_mul_of_nonneg_right v (Nat.cast_nonneg B)).trans (le_add_of_nonneg_left hu))

end SQ
