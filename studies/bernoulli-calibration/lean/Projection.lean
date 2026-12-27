import Laws

/-! Finite elimination with one external real parameter. No sign
restriction is necessary for projection or for feasible back substitution. -/

noncomputable section
namespace Risk
open Finset

structure Line where
  a : VectorR
  b : ℝ
  d : ℝ

instance lineEq : DecidableEq Line := Classical.decEq _

def value (n : ℕ) (a C : VectorR) := ∑ i ∈ range n, a i * C i
def slack (n : ℕ) (r : Line) (t : ℝ) (C : VectorR) := r.b + r.d*t - value n r.a C
def Fits (n : ℕ) (R : Finset Line) (t : ℝ) (C : VectorR) :=
  ∀ r ∈ R, 0 ≤ slack n r t C

def Boxed (n : ℕ) (R : Finset Line) :=
  ∀ j < n, ∃ r ∈ R, ∀ i < n, r.a i = if i = j then 1 else 0

def upper (n : ℕ) (R : Finset Line) := R.filter (fun r => 0 < r.a n)
def lower (n : ℕ) (R : Finset Line) := R.filter (fun r => r.a n < 0)
def cancel (n : ℕ) (u l : Line) : Line :=
  ⟨fun i => u.a n*l.a i - l.a n*u.a i,
    u.a n*l.b - l.a n*u.b,u.a n*l.d - l.a n*u.d⟩

def project (n : ℕ) (R : Finset Line) :=
  R.filter (fun r => r.a n = 0) ∪
    ((upper n R) ×ˢ (lower n R)).image (fun z => cancel n z.1 z.2)

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}

variable {R S : Finset Line} {r u l : Line} {t x : ℝ}

theorem slack_succ (n : ℕ) (r : Line) (t : ℝ) (C : VectorR) :
    slack (n+1) r t C = slack n r t C - r.a n*C n := by
  simp only [slack,value,sum_range_succ,sub_add_eq_sub_sub]

theorem slack_cancel (n : ℕ) (u l : Line) (t : ℝ) (C : VectorR) :
    slack n (cancel n u l) t C = u.a n * slack n l t C - l.a n * slack n u t C := by
  simp only [slack,cancel,value,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  ring

theorem value_eq (h : ∀ j < n, C j = D j) (a : VectorR) : value n a C = value n a D :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem slack_set (n : ℕ) (r : Line) (t x : ℝ) (C : VectorR) :
    slack (n+1) r t (Function.update C n x) = slack n r t C - r.a n*x := by
  rw [slack_succ,Function.update_self,slack,
    value_eq (D := C) (fun j hj => Function.update_of_ne (ne_of_lt hj) x C) r.a]
  rfl

theorem Boxed.upper_ne (h : Boxed (n+1) R) : (upper n R).Nonempty := by
  obtain ⟨r,hr,he⟩ := h n (by omega)
  exact ⟨r,mem_filter.mpr ⟨hr,by simp [he n (by omega)]⟩⟩

theorem Boxed.project (h : Boxed (n+1) R) : Boxed n (Risk.project n R) := by
  intro j hj
  obtain ⟨r,hr,he⟩ := h j (by omega)
  refine ⟨r,mem_union_left _ (mem_filter.mpr ⟨hr,?_⟩),fun i hi => he i (by omega)⟩
  simp [he n (by omega),ne_of_gt hj]

theorem Fits.project (h : Fits (n+1) R t C) : Fits n (Risk.project n R) t C := by
  intro r hr
  rcases mem_union.mp hr with hz | hm
  · obtain ⟨hr,he⟩ := mem_filter.mp hz
    simpa [slack_succ,he] using h r hr
  obtain ⟨⟨u,l⟩,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨hu,hl⟩ := mem_product.mp hp
  obtain ⟨hu,hup⟩ := mem_filter.mp hu
  obtain ⟨hl,hln⟩ := mem_filter.mp hl
  dsimp only at *
  rw [slack_cancel]
  have h₁ := mul_nonneg hup.le (h l hl)
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hln.le (h u hu)
  rw [slack_succ] at h₁ h₂
  linarith

theorem Fits.zero (h : Fits n (Risk.project n R) t C) (hr : r ∈ R) (hz : r.a n = 0) :
    0 ≤ slack n r t C :=
  h r (mem_union_left _ (mem_filter.mpr ⟨hr,hz⟩))

theorem Fits.pair (h : Fits n (Risk.project n R) t C)
    (hu : u ∈ upper n R) (hl : l ∈ lower n R) :
    l.a n * slack n u t C ≤ u.a n * slack n l t C := by
  have hh := h (cancel n u l) (mem_union_right _ (mem_image.mpr
    ⟨(u,l),mem_product.mpr ⟨hu,hl⟩,rfl⟩))
  rwa [slack_cancel,sub_nonneg] at hh

end Risk
