import Characters

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

variable [Fintype G]

def weight (c : E → Spin G) (t : E → ℝ) (S : Finset E) (x : G) : ℝ :=
  ∏ i ∈ S, (1 + t i * c i x)

def moment (c : E → Spin G) (a : Spin G) (t : E → ℝ) (S : Finset E) : ℝ :=
  avg fun x => a x * weight c t S x

def part (c : E → Spin G) (t : E → ℝ) (S : Finset E) : ℝ :=
  avg (weight c t S)

def corr (c : E → Spin G) (a : Spin G) (t : E → ℝ) (S : Finset E) : ℝ :=
  moment c a t S / part c t S

def gap (c : E → Spin G) (a : Spin G) (S : Finset E) (t u : E → ℝ) (e : ℝ) :=
  corr c a t S - e * corr c a u S

theorem fourier (c : E → Spin G) (a : Spin G) (S : Finset E) (r s : E → ℝ) :
    avg (fun x => a x * ∏ i ∈ S, (r i * c i x + s i)) =
    ∑ B ∈ reps c a S, (∏ i ∈ B, r i) * ∏ i ∈ S \ B, s i := by
  simp only [prod_add, mul_sum, prod_mul_distrib]
  rw [avg_sum S.powerset (fun B x =>
    a x * ((∏ i ∈ B, r i) * (∏ i ∈ B, c i x) * ∏ i ∈ S \ B, s i)), reps, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  have eq : (fun x => a x * ((∏ i ∈ B, r i) * (∏ i ∈ B, c i x) * ∏ i ∈ S \ B, s i)) =
      (fun x => a x * bundle c B x * ((∏ i ∈ B, r i) * ∏ i ∈ S \ B, s i)) := by
    funext x
    simp only [bundle]
    ring
  rw [eq, avg_mul]
  split
  next h =>
    simp only [show ∀ x, bundle c B x = a x from h, a.self, avg_const, one_mul]
  next h => rw [orthogonal _ h, zero_mul]

theorem high_temp (c : E → Spin G) (a : Spin G) (S : Finset E) (t : E → ℝ) :
    moment c a t S = ∑ B ∈ reps c a S, ∏ i ∈ B, t i := by
  simpa only [moment, weight, add_comm (1 : ℝ), prod_const_one, mul_one] using
    fourier c a S t (fun _ => 1)

theorem part_series (c : E → Spin G) (S : Finset E) (t : E → ℝ) :
    part c t S = ∑ B ∈ reps c unitSpin S, ∏ i ∈ B, t i := by
  simpa only [moment, part, unitSpin, one_mul] using high_temp c unitSpin S t

def shortfall (t u : E → ℝ) (e : ℝ) (B : Finset E) :=
  (∏ i ∈ B, t i) - e * ∏ i ∈ B, u i

def price (c : E → Spin G) (a : Spin G) (S : Finset E) (t u : E → ℝ) (e : ℝ) :=
  ∑ B ∈ atoms c a S, shortfall t u e B

def active (c : E → Spin G) (t u : E → ℝ) (y : G) (i : E) := t i + u i * c i y

def rest (c : E → Spin G) (t u : E → ℝ) (y : G) (i : E) := 1 + t i * (u i * c i y)

def kernel (c : E → Spin G) (a : Spin G) (t u : E → ℝ) (e : ℝ)
    (B : Finset E) (y : G) :=
  (1 - e * a y) * ∏ i ∈ B, active c t u y i

theorem core_cost (h : Irred c a B) (t u : E → ℝ) (e : ℝ) :
    avg (kernel c a t u e B) = shortfall t u e B := by
  have hp : reps c a B = {B} := by
    ext D
    rw [mem_reps, mem_singleton]
    exact ⟨fun hd => h.2 _ hd.1 hd.2, by rintro rfl; exact ⟨Subset.rfl, h.1⟩⟩
  have hq : reps c unitSpin B = {∅} := by
    ext D
    rw [mem_reps, mem_singleton]
    exact ⟨fun hd => no_loop h hd.1 hd.2, by
      rintro rfl
      exact ⟨empty_subset _, by intro x; simp [bundle, unitSpin]⟩⟩
  have ha := fourier c a B u t
  have hb := fourier c unitSpin B u t
  rw [hp, sum_singleton, Finset.sdiff_self, prod_empty, mul_one] at ha
  rw [hq, sum_singleton, prod_empty, Finset.sdiff_empty, one_mul] at hb
  simp only [unitSpin, one_mul] at hb
  have hk : kernel c a t u e B =
      fun y => (∏ i ∈ B, (u i * c i y + t i)) -
        e * (a y * ∏ i ∈ B, (u i * c i y + t i)) := by
    funext y
    simp only [kernel, active, add_comm (t _), sub_mul, one_mul, mul_assoc]
  rw [hk, avg_sub, mul_avg, ha, hb]
  rfl

theorem doubled (c : E → Spin G) (a : Spin G) (S : Finset E) (t u : E → ℝ) (y : G) :
    avg (fun x => a x * (weight c t S x * weight c u S (x + y))) =
    ∑ B ∈ reps c a S, (∏ i ∈ B, active c t u y i) * ∏ i ∈ S \ B, rest c t u y i := by
  rw [← fourier]
  congr 1
  funext x
  unfold weight
  rw [← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [(c i).add, active, rest]
  have hh := (c i).self x
  linear_combination t i * u i * c i y * hh

def term (c : E → Spin G) (a : Spin G) (S : Finset E) (t u : E → ℝ) (e : ℝ)
    (B : Finset E) :=
  avg fun y => kernel c a t u e B y * ∏ i ∈ S \ B, rest c t u y i

theorem replica_identity (c : E → Spin G) (a : Spin G) (S : Finset E) (t u : E → ℝ) (e : ℝ) :
    moment c a t S * part c u S - e * (part c t S * moment c a u S) =
    ∑ B ∈ reps c a S, term c a S t u e B := by
  let f := fun x y => a x * weight c t S x * weight c u S y -
    e * (weight c t S x * (a y * weight c u S y))
  have H : moment c a t S * part c u S - e * (part c t S * moment c a u S) =
      avg (fun x => avg (f x)) := by
    simp only [f, avg_sub, mul_avg, avg_mul, moment, part]
  rw [H]
  have hs : (fun x => avg (f x)) = (fun x => avg (fun y => f x (x + y))) :=
    funext fun x => (avg_shift x _).symm
  rw [hs, avg_comm (fun x y => f x (x + y))]
  unfold term
  rw [← avg_sum]
  congr 1
  funext y
  have hf : (fun x => f x (x + y)) =
      (fun x => (1 - e * a y) * (a x * (weight c t S x * weight c u S (x + y)))) := by
    funext x
    dsimp [f]
    rw [a.add]
    ring
  rw [hf, mul_avg, doubled, mul_sum]
  exact sum_congr rfl fun B _ => (mul_assoc _ _ _).symm

end Frustration
