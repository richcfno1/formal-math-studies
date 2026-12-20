import Slack

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem tangent {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    2/s - (1/s^2)*x ≤ 1/x := by
  field_simp
  nlinarith [sq_nonneg (s-x)]

def gain (x : ℝ) := 10*x/(10+x)
def hub (x : ℝ) := 10*(x+1)/(10+x)

theorem hubMono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : hub a ≤ hub b := by
  unfold hub
  have : 0 ≤ b := ha.trans h
  field_simp
  linarith

namespace Rooted

variable (R : Rooted G)
include R

theorem sizeReal : (R.tail.card:ℝ) + 1 = Fintype.card V := by exact_mod_cast R.sizeTail

theorem posReal (x : V) : 1 ≤ (G.degree x:ℝ) := by exact_mod_cast R.pos x

theorem starVal {f : Weight} (hf : Sym f) :
    ti f (star (Fintype.card V)) = (R.tail.card:ℝ)*f (R.tail.card:ℝ) 1 := by
  have t : Fintype.card V - 1 = R.tail.card := by have := R.sizeTail; omega
  rw [star,t,starValue hf]

theorem starLeast : ti (recip F) (star (Fintype.card V)) ≤ ti (recip F) G := by
  let s := F R.tail.card 1
  have u : 1 ≤ (R.tail.card:ℝ) := by
    have q := R.order
    have k := R.sizeTail
    exact_mod_cast (by omega : 1 ≤ R.tail.card)
  have p : 0 < s := good.2 _ _ u le_rfl
  have l := R.starBest
  rw [R.starVal sym] at l
  have z := mul_le_mul_of_nonneg_left l (show 0 ≤ 1/s^2 by positivity)
  rw [R.starVal sym.reciprocal,R.total sym.reciprocal]
  calc
    _ = (R.tail.card:ℝ)*(2/s) - 1/s^2 * ((R.tail.card:ℝ)*s) := by
      change (R.tail.card:ℝ)*(1/s) = _
      field_simp
      ring
    _ ≤ (R.tail.card:ℝ)*(2/s) - 1/s^2 * ti F G := by linarith
    _ = ∑ v ∈ R.tail, (2/s - (1/s^2)*F (G.degree (R.par v)) (G.degree v)) := by
      rw [R.total sym,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => tangent p
      (good.2 _ _ (R.posReal _) (R.posReal _))

theorem starHub : ti (recip F) (star (Fintype.card V)) = hub (Fintype.card V-2:ℝ) := by
  rw [R.starVal sym.reciprocal,recip,leaf,← R.sizeReal]
  unfold hub
  rw [div_div_eq_mul_div]
  ring

theorem extra :
    ti (recip F) G - ti (recip F) (star (Fintype.card V)) ≤
      ∑ v ∈ R.tail, gain (w G v) := by
  let g (v : V) := 10/(10+w G v)
  have l : ti (recip F) G ≤ ∑ v ∈ R.tail, g (R.par v) := by
    rw [R.total sym.reciprocal]
    apply Finset.sum_le_sum
    intro v _
    have k := lower (R.posReal (R.par v)) (R.posReal v)
    have p : 0 < ((G.degree (R.par v):ℝ) + 9)/10 := by positivity
    exact (one_div_le_one_div_of_le p k).trans_eq (by unfold g w; rw [div_div_eq_mul_div]; ring)
  rw [R.countBy] at l
  have e (v : V) : (G.degree v - 1:ℝ)*g v = gain (w G v) := by unfold g gain w; ring
  simp_rw [e] at l
  have q : (G.degree R.root:ℝ)*g R.root = hub (w G R.root) := by unfold hub g w; ring
  rw [q] at l
  have a : 0 ≤ R.mass := Finset.sum_nonneg fun _ _ => R.nz _
  have b : w G R.root ≤ Fintype.card V-2 := by linarith [R.add]
  rw [R.starHub]
  linarith [hubMono (R.nz _) b]

end Rooted

end
end Gao
