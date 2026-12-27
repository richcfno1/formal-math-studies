import Coordinates

/-! Finite path expectations for a lazy, uniformized walk. The test function
receives the initial state, final state, and centered current. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

def plus (P : Profile ι) (B : Rates ι) (t : ℝ) (i : ι) := t*(1+B.b i)/P.p i
def minus (P : Profile ι) (B : Rates ι) (t : ℝ) (i : ι) := t*B.b (P.s.symm i)/P.p i
def stay (P : Profile ι) (B : Rates ι) (t : ℝ) (i : ι) := 1-plus P B t i-minus P B t i

structure Clock (P : Profile ι) (B : Rates ι) where
  t : ℝ
  pos : 0 < t
  idle : ∀ i, 0 ≤ stay P B t i

variable {P : Profile ι} {B : Rates ι} (C : Clock P B)
theorem clock_exists (P : Profile ι) (B : Rates ι) : Nonempty (Clock P B) := by
  let u := fun i => P.p i/(1+B.b i+B.b (P.s.symm i))
  have hu (i) : 0 < 1+B.b i+B.b (P.s.symm i) :=
    add_pos (add_pos one_pos (B.pos i)) (B.pos _)
  obtain ⟨j,_,hm⟩ := exists_min_image univ u univ_nonempty
  refine ⟨u j,div_pos (P.pos j) (hu j),?_⟩
  intro i
  have h := (le_div_iff₀ (hu i)).mp (hm i (mem_univ _))
  unfold stay plus minus
  have hi := P.pos i
  field_simp
  linarith only [h]

omit [Nonempty ι]

abbrev Test (ι : Type) := ι → ι → ℝ → ℝ

def advance (d : ι → ℝ) (F : Test ι) : Test ι := fun i j x =>
  plus P B C.t j * F i (P.s j) (x+d j-C.t) +
  minus P B C.t j * F i (P.s.symm j) (x-d (P.s.symm j)-C.t) +
  stay P B C.t j * F i j (x-C.t)

def paths (d : ι → ℝ) : ℕ → Test ι → ℝ
  | 0,F => ∑ i, P.p i * F i i 0
  | n+1,F => paths d n (advance C d F)

variable (d : ι → ℝ)
theorem plus_pos (i : ι) : 0 < plus P B C.t i :=
  div_pos (mul_pos C.pos (add_pos one_pos (B.pos _))) (P.pos _)

theorem minus_pos (i : ι) : 0 < minus P B C.t i :=
  div_pos (mul_pos C.pos (B.pos _)) (P.pos _)

theorem path_mono (n : ℕ) (F G : Test ι) (h : ∀ i j x, F i j x ≤ G i j x) :
    paths C d n F ≤ paths C d n G := by
  induction n generalizing F G with
  | zero => exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i i 0) (P.pos _).le
  | succ n ih =>
    apply ih
    intro i j x
    unfold advance
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (h _ _ _) (plus_pos C j).le)
      (mul_le_mul_of_nonneg_left (h _ _ _) (minus_pos C j).le))
      (mul_le_mul_of_nonneg_left (h _ _ _) (C.idle j))

theorem path_add (n : ℕ) (F G : Test ι) :
    paths C d n (fun i j x => F i j x + G i j x) = paths C d n F + paths C d n G := by
  induction n generalizing F G with
  | zero => simp [paths,mul_add,sum_add_distrib]
  | succ n ih =>
    rw [paths,paths,paths,← ih]
    congr 1
    funext i j x
    unfold advance
    ring

theorem path_mul (n : ℕ) (a : ℝ) (F : Test ι) :
    paths C d n (fun i j x => a * F i j x) = a * paths C d n F := by
  induction n generalizing F with
  | zero =>
    rw [paths,paths,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | succ n ih =>
    rw [paths,paths,← ih]
    congr 1
    funext i j x
    unfold advance
    ring

theorem path_sub (n : ℕ) (F G : Test ι) :
    paths C d n (fun i j x => F i j x - G i j x) = paths C d n F - paths C d n G := by
  have h := path_add C d n F (fun i j x => (-1)*G i j x)
  rw [path_mul] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

theorem start_law (n : ℕ) (g : ι → ℝ) :
    paths C d n (fun i _ _ => g i) = ∑ i, P.p i*g i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paths,← ih]
    congr 1
    funext i j x
    unfold advance stay
    ring

theorem mass (n : ℕ) (a : ℝ) : paths C d n (fun _ _ _ => a) = a := by
  rw [start_law C d n (fun _ => a),← sum_mul,P.mass,one_mul]
end RingFlow
