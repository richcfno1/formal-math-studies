import Adversary
/-! An oblivious lower bound. The nested input depends only on the mean
policy and witnesses all thresholds at once, before the seed is drawn. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

structure Lottery (ι : Type*) [Fintype ι] (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  R : Ω → Rule ι
  pos : ∀ ω, 0 ≤ w ω
  norm : ∑ ω, w ω = 1

variable {Ω : Type*} [Fintype Ω]

def mean (P : Lottery ι Ω) (f : Ω → ℝ) := ∑ ω, P.w ω * f ω

def certain (R : Rule ι) : Lottery ι Unit where
  w := fun _ => 1
  R := fun _ => R
  pos := fun _ => zero_le_one
  norm := by simp

variable (P : Lottery ι Ω)

theorem mean_const (t : ℝ) : mean P (fun _ => t) = t := by
  rw [mean,← sum_mul,P.norm,one_mul]

theorem mean_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : mean P f ≤ mean P g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.pos ω)

theorem mean_sub (f g : Ω → ℝ) :
    mean P (fun ω => f ω - g ω) = mean P f - mean P g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_amount (x : Ω → ι → ℝ) (S : Finset ι) :
    mean P (fun ω => amt (x ω) S) = amt (fun i => mean P (fun ω => x ω i)) S := by
  simp only [mean,amt,mul_sum]
  rw [sum_comm]

def average (P : Lottery ι Ω) : Rule ι where
  split := fun h j i => mean P (fun ω => (P.R ω).split h j i)
  valid := by
    intro h j
    refine ⟨fun i => ?_,fun i hi => ?_,?_⟩
    · exact sum_nonneg fun ω _ => mul_nonneg (P.pos ω) (((P.R ω).valid h j).pos i)
    · rw [show (fun ω => (P.R ω).split h j i) = (fun _ => 0) from
        funext fun ω => ((P.R ω).valid h j).out i hi,mean_const]
    · rw [total,← mean_amount P (fun ω => (P.R ω).split h j),show
        (fun ω => amt ((P.R ω).split h j) univ) = (fun _ => j.work) from
        funext fun ω => ((P.R ω).valid h j).exact_work,mean_const]

theorem average_residual (a : ι → ℝ) (h : List (Job ι)) (i : ι) :
    mean P (fun ω => residual (P.R ω) a h i) = residual (average P) a h i := by
  induction h with
  | nil => exact mean_const P _
  | cons j h ih =>
    simp only [residual]
    rw [mean_sub,ih]
    rfl

theorem average_amt (a : ι → ℝ) (h : List (Job ι)) (S : Finset ι) :
    mean P (fun ω => amt (residual (P.R ω) a h) S) = amt (residual (average P) a h) S := by
  rw [mean_amount P (fun ω => residual (P.R ω) a h)]
  exact sum_congr rfl fun i _ => average_residual P a h i

def expected (P : Lottery ι Ω) (a : ι → ℝ) (h : List (Job ι)) (t : ℝ) :=
  mean P (fun ω => deficit (residual (P.R ω) a h) t)

theorem expected_certain (R : Rule ι) (a : ι → ℝ) (h : List (Job ι)) (t : ℝ) :
    expected (certain R) a h t = deficit (residual R a h) t := mean_const (certain R) (deficit (residual R a h) t)

theorem deficit_jensen (a : ι → ℝ) (h : List (Job ι)) (t : ℝ) :
    deficit (residual (average P) a h) t ≤ expected P a h t := by
  let S := low (residual (average P) a h) t
  have he := mean_mono P (fun ω => deficit_bound (residual (P.R ω) a h) t S)
  rw [mean_sub,mean_const,average_amt] at he
  rw [deficit_eq]
  exact he

theorem all_thresholds (a : ι → ℝ) (hb : Profile β) :
    ∃ H, Ladder β univ [] H ∧ Feasible β H ∧
      (∀ k ≤ Fintype.card ι, ∃ S : Finset ι, S.card = k ∧
        mean P (fun ω => amt (residual (P.R ω) a H) S) ≤ tail a β k) ∧
      ∀ t, envelope a β t ≤ expected P a H t := by
  obtain ⟨H,hL,hw⟩ := adversary (average P) a hb
  refine ⟨_,hL,ladder_feasible hb hL,fun k hk => ?_,fun t =>
    (witnesses_deficit hw t).trans (deficit_jensen P a H t)⟩
  obtain ⟨S,hs,he⟩ := hw k hk
  exact ⟨S,hs,(average_amt P a H S).le.trans he⟩

theorem minimax_iff [Nonempty Ω] (a : ι → ℝ) (hb : Profile β) (b : ℝ → ℝ) :
    (∃ P : Lottery ι Ω, ∀ h, Feasible β h → ∀ t, expected P a h t ≤ b t) ↔
    ∀ t, envelope a β t ≤ b t := by
  constructor
  · rintro ⟨Q,hQ⟩ t
    obtain ⟨h,_,hf,_,hw⟩ := all_thresholds Q a hb
    exact (hw t).trans (hQ h hf t)
  · intro h
    let ω₀ : Ω := Classical.arbitrary Ω
    let Q : Lottery ι Ω := ⟨fun ω => if ω = ω₀ then 1 else 0,fun _ => water a,
      fun ω => by split <;> simp,by simp⟩
    refine ⟨Q,fun j hj t => ?_⟩
    exact (mean_const Q (deficit (residual (water a) a j) t)).le.trans
      ((universal_upper a hb hj t).trans (h t))

end Reserve
