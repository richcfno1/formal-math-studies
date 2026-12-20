import Schedule
open Finset
namespace PartialSums
variable {b p n d : ℕ} {Q : Finset ℕ}

def trap (r h u v k : ℕ) : ℕ :=
  (if k = 0 then r else 0) + if u ≤ k ∧ k < v then h else 0

theorem trapRow {r h u v : ℕ} (hu : 0 < u) (hh : h < p) (hr : r < p)
    (hp : p ≤ b) : Rows b p (range n) (trap r h u v) := by
  intro i _
  have h0 : trap r h u v i < p := by
    unfold trap
    split <;> split <;> omega
  exact validLow (h0.trans_le hp) h0

theorem trapSmall {r h u v j : ℕ} (hj : j ≤ u) :
    (range j).sum (trap r h u v) = if 0 < j then r else 0 := by
  have e : ∀ k ∈ range j, trap r h u v k = if k = 0 then r else 0 := by
    intro k hk
    have := mem_range.mp hk
    simp [trap,show ¬ u ≤ k by omega]
  rw [sum_congr rfl e]
  simp

theorem trapBig {r h u v j : ℕ} (hu : 0 < u) (hv : u ≤ v) (hj : v ≤ j) :
    (range j).sum (trap r h u v) = r + (v-u)*h := by
  unfold trap
  rw [sum_add_distrib,← sum_filter]
  have e : (range j).filter (fun k => u ≤ k ∧ k < v) = Ico u v := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,e,sum_filter (p:=fun a => a=0),sum_const,Nat.card_Ico,smul_eq_mul]
  simp [show 0 < j by omega]

theorem trapFails {r h u v : ℕ} (hp : p.Prime) (hb : p ≤ b)
    (hu : 0 < u) (hv : u ≤ v) (hn : v ≤ n) (hh : h < p) (hr : r < p)
    (hx : p ≤ r+(v-u)*h) : ¬Survives b p (range n) (trap r h u v) := by
  have hs := trapRow (n:=n) (v:=v) hu hh hr hb
  intro hz
  have hc := (criterion (hp.two_le.trans hb) hp hs).mp hz
  have hl : (range n).sum (trap r h u v) < p := by
    have he : (range n).sum (trap r h u v) = ∑ i ∈ range n, digit b (trap r h u v i) 0 := by
      apply sum_congr rfl
      intro i _
      rw [units,Nat.mod_eq_of_lt]
      unfold trap
      split <;> split <;> omega
    exact he.trans_lt (hc 0)
  rw [trapBig hu hv hn] at hl
  omega

end PartialSums
