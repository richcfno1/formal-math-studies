import Projection

/-! Pick the largest extension after eliminating the last coordinate.
For rows with at most one positive coefficient these choices jointly
maximize every coordinate. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}

def peak (n : ℕ) (R : Finset Line) (t : ℝ) (C : VectorR) :=
  let E := (upper n R).image (fun r => slack n r t C/r.a n)
  if h : E.Nonempty then E.min' h else 0

theorem peak_spec (h : Boxed (n+1) R) (t : ℝ) (C : VectorR) :
    (∃ r ∈ upper n R, peak n R t C = slack n r t C/r.a n) ∧
    ∀ r ∈ upper n R, peak n R t C ≤ slack n r t C/r.a n := by
  let E := (upper n R).image (fun r => slack n r t C/r.a n)
  have he : E.Nonempty := h.upper_ne.image _
  unfold peak
  dsimp only
  rw [dite_eq_left he]
  obtain ⟨r,hr,hr'⟩ := mem_image.mp (min'_mem E he)
  exact ⟨⟨r,hr,hr'.symm⟩,fun u hu => min'_le E _ (mem_image_of_mem _ hu)⟩

theorem extend (h : Boxed (n+1) R) (g : Fits n (project n R) t C) :
    Fits (n+1) R t (Function.update C n (peak n R t C)) := by
  obtain ⟨⟨u,hu,he⟩,hm⟩ := peak_spec h t C
  intro r hr
  rw [slack_set,sub_nonneg]
  rcases lt_trichotomy (r.a n) 0 with hl | hz | hp
  · have hp := (mem_filter.mp hu).2
    rw [he,← mul_div_assoc,div_le_iff₀ hp,mul_comm (slack n r t C)]
    exact g.pair hu (mem_filter.mpr ⟨hr,hl⟩)
  · rw [hz,zero_mul]; exact g.zero hr hz
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (hm r (mem_filter.mpr ⟨hr,hp⟩))

def terminal : ℕ → Finset Line → Finset Line
  | 0,R => R
  | n+1,R => terminal n (project n R)

def solve : ℕ → Finset Line → ℝ → VectorR
  | 0,_,_ => fun _ => 0
  | n+1,R,t =>
    let C := solve n (project n R) t
    Function.update C n (peak n R t C)

def Pass (n : ℕ) (R : Finset Line) (t : ℝ) :=
  ∀ r ∈ terminal n R, 0 ≤ r.b+r.d*t

theorem Fits.pass (h : Fits n R t C) : Pass n R t := by
  induction n generalizing R with
  | zero => simpa [Pass,terminal,Fits,slack,value] using h
  | succ n ih => exact ih h.project

theorem solve_fits (h : Boxed n R) (hp : Pass n R t) : Fits n R t (solve n R t) := by
  induction n generalizing R with
  | zero => simpa [Pass,terminal,Fits,slack,value] using hp
  | succ n ih => exact extend h (ih h.project hp)

theorem pass_iff (h : Boxed n R) : Pass n R t ↔ ∃ C, Fits n R t C :=
  ⟨fun hp => ⟨_,solve_fits h hp⟩,fun ⟨_,hc⟩ => hc.pass⟩

def Single (n : ℕ) (a : VectorR) :=
  ∀ i < n, ∀ j < n, 0 < a i → 0 < a j → i = j

def Directed (n : ℕ) (R : Finset Line) :=
  ∀ r ∈ R, Single n r.a

theorem Single.rest (h : Single (n+1) r.a) (hp : 0 < r.a n) (hi : i < n) :
    r.a i ≤ 0 :=
  le_of_not_gt (fun h' => hi.ne (h i (by omega) n (by omega) h' hp))

theorem cancel_sign (hu : Single (n+1) u.a) (hp : 0 < u.a n) (hl : l.a n < 0)
    (hi : i < n) (h : 0 < (cancel n u l).a i) : 0 < l.a i := by
  by_contra! h'
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hp.le h'
  have h₂ := mul_nonneg_of_nonpos_of_nonpos hl.le (hu.rest hp hi)
  exact (not_lt_of_ge h₂) ((sub_pos.mp h).trans_le h₁)

theorem Directed.project (h : Directed (n+1) R) : Directed n (Risk.project n R) := by
  intro r hr i hi j hj hp hq
  rcases mem_union.mp hr with hz | hm
  · exact h r (mem_filter.mp hz).1 i (by omega) j (by omega) hp hq
  obtain ⟨⟨u,l⟩,hu,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨ha',hu'⟩ := mem_filter.mp ha
  obtain ⟨hb',hl'⟩ := mem_filter.mp hb
  dsimp only at *
  exact h l hb' i (by omega) j (by omega)
    (cancel_sign (h u ha') hu' hl' hi hp) (cancel_sign (h u ha') hu' hl' hj hq)

theorem peak_bound (h : Boxed (n+1) R) (g : Directed (n+1) R) (hf : Fits (n+1) R t C)
    (hd : ∀ i < n, C i ≤ D i) : C n ≤ peak n R t D := by
  obtain ⟨u,hu,he⟩ := (peak_spec h t D).1
  obtain ⟨hr,hp⟩ := mem_filter.mp hu
  have hv : value n u.a D ≤ value n u.a C :=
    sum_le_sum (fun i hi => mul_le_mul_of_nonpos_left (hd i (mem_range.mp hi))
      ((g u hr).rest hp (mem_range.mp hi)))
  rw [he,le_div_iff₀ hp,mul_comm]
  have hx := hf u hr
  rw [slack_succ,sub_nonneg] at hx
  exact hx.trans (sub_le_sub le_rfl hv)

theorem greatest (h : Boxed n R) (g : Directed n R) (hf : Fits n R t C) :
    ∀ i < n, C i ≤ solve n R t i := by
  induction n generalizing R with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have hd := ih h.project g.project hf.project
    rw [solve]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he | hi
    · subst i
      rw [Function.update_self]
      exact peak_bound h g hf hd
    · rw [Function.update_of_ne hi.ne]
      exact hd i hi

end Risk
