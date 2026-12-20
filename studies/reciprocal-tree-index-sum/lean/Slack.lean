import Root
import Point

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def w (G : SimpleGraph V) (v : V) : ℝ := (G.degree v:ℝ)-1

def penalty (a b c : ℝ) := 2*(a-b)*c + frac b * frac c

theorem tax {a b c : ℝ} (pb : 0 ≤ b) (pc : 0 ≤ c) (ba : b ≤ a) (ca : c ≤ a) :
    (frac c)^2 ≤ penalty a b c := by
  have q := fracRange c pc
  unfold penalty
  rcases le_total c b with h|h
  · nlinarith [mul_le_mul_of_nonneg_right (fracMono pc h) q.1,
      mul_nonneg (sub_nonneg.mpr ba) pc]
  have m : frac c - frac b ≤ c-b := by
    unfold frac
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (show 1 ≤ (1+c)*(1+b) by nlinarith) (sub_nonneg.mpr h)]
  have k := mul_le_mul_of_nonneg_right m q.1
  nlinarith [mul_le_mul_of_nonneg_left q.2.1 (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr ca) pc,mul_nonneg (sub_nonneg.mpr ba) pc]

namespace Rooted

variable (R : Rooted G)
include R

def mass := ∑ x ∈ R.tail, w G x

theorem nz (x : V) : 0 ≤ w G x := by
  unfold w
  exact sub_nonneg.mpr (by exact_mod_cast R.pos x)

theorem maxW (x : V) : w G x ≤ w G R.root := by
  unfold w
  gcongr
  exact R.largest x

theorem sumW : ∑ x, w G x = (Fintype.card V:ℝ)-2 := by
  have e := R.tree.card_edgeFinset
  have h : ∑ v, G.degree v + 2 = 2*Fintype.card V := by
    rw [G.sum_degrees_eq_twice_card_edges]
    have := R.order
    omega
  have q : ∑ v, (G.degree v:ℝ) + 2 = 2*(Fintype.card V:ℝ) := by exact_mod_cast h
  simp only [w,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith

theorem add : R.mass + w G R.root = (Fintype.card V:ℝ)-2 :=
  (R.split (w G)).trans R.sumW

theorem incident :
    ∑ x ∈ R.tail, (w G (R.par x) + w G x) =
      (∑ x ∈ R.tail, w G x ^ 2) + w G R.root ^ 2 + ((Fintype.card V:ℝ)-2) := by
  have t (x : V) : (G.degree x:ℝ) * w G x = w G x ^ 2 + w G x := by unfold w; ring
  rw [R.degrees]
  simp_rw [t,Finset.sum_add_distrib,R.sumW,R.split]

theorem starTI :
    ti F (star (Fintype.card V)) =
      ((Fintype.card V:ℝ)-1)*(1+((Fintype.card V:ℝ)-2)/10) := by
  have n := R.order
  rw [star,starValue sym,leaf,Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  push_cast
  ring

theorem expand :
    10 * ti F G =
      10*R.tail.card + (∑ x ∈ R.tail, (w G (R.par x) + w G x)) +
      2*w G R.root * R.mass -
      ∑ x ∈ R.tail, penalty (w G R.root) (w G (R.par x)) (w G x) := by
  have t (x : V) :
      10 * F (G.degree (R.par x)) (G.degree x) =
        10 + (w G (R.par x) + w G x) + 2*w G R.root*w G x -
        penalty (w G R.root) (w G (R.par x)) (w G x) := by
    unfold F penalty w
    ring
  rw [R.total sym,Finset.mul_sum]
  simp_rw [t,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,mass]
  ring

theorem deficit :
    10 * (ti F (star (Fintype.card V)) - ti F G) =
      R.mass^2 - (∑ x ∈ R.tail, w G x ^ 2) +
      ∑ x ∈ R.tail, penalty (w G R.root) (w G (R.par x)) (w G x) := by
  rw [mul_sub,R.starTI,R.expand,R.incident]
  have k : (R.tail.card:ℝ)+1=Fintype.card V := by exact_mod_cast R.sizeTail
  have l : (Fintype.card V:ℝ) = R.mass + w G R.root + 2 := by linarith [R.add]
  have m : (R.tail.card:ℝ) = R.mass + w G R.root + 1 := by linarith
  rw [l,m]
  ring

theorem deficitLB :
    R.mass^2 - (∑ x ∈ R.tail, w G x ^ 2) + (∑ x ∈ R.tail, frac (w G x) ^ 2) ≤
      10 * (ti F (star (Fintype.card V)) - ti F G) := by
  rw [R.deficit]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ =>
    tax (R.nz _) (R.nz _) (R.maxW _) (R.maxW _))

theorem starBest : ti F G ≤ ti F (star (Fintype.card V)) := by
  have k (x : V) (h : x ∈ R.tail) : w G x ≤ R.mass :=
    Finset.single_le_sum (f:=w G) (fun v _ => R.nz v) h
  have l : (∑ x ∈ R.tail, w G x ^ 2) ≤ R.mass^2 := by
    calc
      _ ≤ ∑ x ∈ R.tail, R.mass * w G x := Finset.sum_le_sum fun x h =>
        by rw [sq]; exact mul_le_mul_of_nonneg_right (k x h) (R.nz _)
      _ = _ := by rw [← Finset.mul_sum,sq]; rfl
  have s : 0 ≤ ∑ x ∈ R.tail, frac (w G x)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [R.deficitLB]

end Rooted

end
end Gao
