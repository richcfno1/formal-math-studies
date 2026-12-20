import Origin

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V}

namespace Rooted

variable (R : Rooted G)

def bonus (x : V) := if R.par x = R.root then gain (G.degree R.root) else 0
def extra (x : V) := (R.kids x).card - 1
def credit (x : V) :=
  (R.kids x).card * base + loss * ((∑ z ∈ R.kids x, alive G z) - alive G x) +
    R.bonus x * alive G x + 2 * (R.extra x:ℝ)

theorem bonusPos (d : 3 ≤ G.degree R.root) (x : V) : 0 ≤ R.bonus x := by
  unfold bonus
  split
  · linarith [gainBounds d,lossBounds]
  exact le_rfl

theorem surplus (n : x ≠ R.root) : (R.kids x).card = (R.extra x:ℝ) + alive G x := by
  have := R.count n
  unfold extra alive
  split
  · rw [Nat.cast_sub (by omega : 1 ≤ (R.kids x).card),Nat.cast_one]
    ring
  rw [show (R.kids x).card=0 by omega]
  simp

theorem edgeLow (d : 3 ≤ G.degree R.root) (n : x ≠ R.root) (k : z ∈ R.kids x) :
    base-loss+loss*alive G z+R.bonus x ≤ w (G.degree x) (G.degree (R.par x)) (G.degree z) := by
  have a : 2 ≤ G.degree x := by
    have := R.count n
    have := card_pos.mpr ⟨z,k⟩
    omega
  have c : 1 ≤ G.degree z := by
    have := R.count (R.kid.mp k).1
    omega
  unfold bonus alive
  by_cases j : R.par x = R.root
  · rw [ite_eq_left j,j]
    split
    next v => rw [gain]; linarith [monoW a (le_refl (G.degree R.root)) v]
    simp only [mul_zero,add_zero]
    exact (leafPremium d).trans (monoW a le_rfl c)
  rw [ite_eq_right j,add_zero]
  split
  next v => linarith [tailBase,monoW a (R.nextUp n j) v]
  linarith [tailBase,monoW a (R.nextUp n j) c]

theorem branchLow (n : x ≠ R.root) :
    (R.extra x:ℝ) * (2+loss) ≤ sectionSum G x (R.kids x) := by
  have p (z : V) (t : z ∈ R.kids x) : 1 ≤ G.degree z := by
    have := R.count (R.kid.mp t).1
    omega
  have b : R.kids x ⊆ G.neighborFinset x := fun _ k => (mem_neighborFinset _ _ _).mpr (R.child k).1
  apply le_trans _ (pairLower b p)
  have t := R.count n
  by_cases a : 3 ≤ G.degree x
  · have e : (R.extra x:ℝ) ≤ ((R.kids x).card.choose 2:ℝ) := by exact_mod_cast choosePay _
    exact mul_le_mul e (branchPay a) (by linarith [lossBounds]) (by positivity)
  have f : R.extra x = 0 := by unfold extra; omega
  rw [f,Nat.cast_zero,zero_mul]
  unfold w
  positivity

theorem outsideRoot (n : x ≠ R.root) :
    charge G x = sectionSum G x (R.kids x) +
      ∑ z ∈ R.kids x, w (G.degree x) (G.degree (R.par x)) (G.degree z) :=
  separate (R.notChild n) (R.nbr n)

theorem localLow (d : 3 ≤ G.degree R.root) (n : x ≠ R.root) :
    R.credit x ≤ charge G x := by
  rw [R.outsideRoot n]
  apply le_trans _ (add_le_add (R.branchLow n) (sum_le_sum fun _ j => R.edgeLow d n j))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,credit]
  rw [R.surplus n]
  linarith [mul_nonneg (R.bonusPos d x) (Nat.cast_nonneg (α:=ℝ) (R.extra x))]

theorem localSharp (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2)
    (link : ∀ x z, x ∈ R.active → z ∈ R.kids x → G.degree z = 2)
    (n : x ≠ R.root) : charge G x = R.credit x := by
  rw [R.outsideRoot n]
  have c := R.count n
  have e : (R.kids x).card ≤ 1 := by have := clean x n; omega
  have u : (R.kids x).powersetCard 2 = ∅ := by
    rw [← card_eq_zero,card_powersetCard,Nat.choose_eq_zero_of_lt (by omega)]
  rw [credit,sectionSum,u,sum_empty,zero_add,extra,show (R.kids x).card-1=0 by omega]
  rcases Nat.eq_zero_or_pos (R.kids x).card with h|h
  · have l : alive G x=0 := ite_eq_right (by omega)
    simp [card_eq_zero.mp h,l]
  obtain ⟨z,r⟩ := card_eq_one.mp (show (R.kids x).card = 1 by omega)
  have k : z ∈ R.kids x := r.symm ▸ mem_singleton_self _
  have v := (R.kid.mp k).1
  rw [r,sum_singleton,sum_singleton,card_singleton,show G.degree x = 2 by omega,
    show alive G x=1 from ite_eq_left (by omega)]
  unfold bonus alive
  by_cases j : R.par x=R.root
  · have t : x ∈ R.active := R.onActive.mpr ⟨by rw [← j]; exact (R.back x n).1.symm,by omega⟩
    rw [ite_eq_left j,j,link x z t k,ite_eq_left le_rfl,gain]
    push_cast
    ring
  rw [ite_eq_right j,le_antisymm (clean _ j) (R.nextUp n j)]
  have := clean z v
  have := R.count v
  by_cases b : 2 ≤ G.degree z
  · rw [ite_eq_left b,show G.degree z=2 by omega,tailBase.1]
    push_cast
    ring
  rw [ite_eq_right b,show G.degree z=1 by omega,tailBase.2]
  push_cast
  ring

end Rooted

end
end Spider
