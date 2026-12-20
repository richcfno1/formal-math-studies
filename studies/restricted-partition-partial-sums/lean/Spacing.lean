import Trap
open Finset
namespace PartialSums
variable {b p n d : ℕ} {Q : Finset ℕ}

theorem needLast (hp : p.Prime) (hb : p ≤ b)
    (hd : Detects b p n Q) (hn : 2 ≤ n) : n ∈ Q := by
  have hm := hp.two_le
  by_contra h
  let K := trap 1 (p-1) (n-1) n
  have hr : Rows b p (range n) K :=
    trapRow (by omega) (by omega) hm hb
  have ht : Seen b p n Q K := by
    intro j hj hle
    have hne : j ≠ n := by rintro rfl; contradiction
    unfold K
    rw [trapSmall (by omega)]
    split <;> exact validLow (by omega) (by omega)
  exact trapFails hp hb (by omega) (by omega) le_rfl (by omega) hm
    (show p ≤ 1+(n-(n-1))*(p-1) by rw [show n-(n-1) = 1 by omega,one_mul]; omega)
    ((hd K hr).mpr ht)

theorem needSpacing (hp : p.Prime) (hb : p ≤ b)
    (h1 : (d+1)*(p-1) < b) (h2 : b ≤ (d+2)*(p-1))
    (hd : Detects b p n Q) : Schedule d n Q := by
  refine ⟨needLast hp hb hd,?_⟩
  intro j hj hjn
  by_contra! h
  have h0 := h 1 (mem_insert_self _ _) (by omega)
  let u := j-(d+1)
  let r := b-(d+1)*(p-1)
  have hu : 0 < u := by unfold u; omega
  have huj : u ≤ j := by unfold u; omega
  have hr : r < p := by
    unfold r
    rw [show d+2 = (d+1)+1 from rfl,add_mul,one_mul] at h2
    omega
  have hf : r+(j-u)*(p-1) = b := by
    rw [show j-u = d+1 by unfold u; omega]
    exact Nat.sub_add_cancel h1.le
  let K := trap r (p-1) u j
  have hm := hp.two_le
  have hs : Rows b p (range n) K := trapRow hu (by omega) hr hb
  have ht : Seen b p n Q K := by
    intro i hi _
    unfold K
    by_cases hl : i < j
    · have hi' := h i (mem_insert_of_mem hi) hl
      rw [trapSmall (show i ≤ u by unfold u; omega)]
      split <;> exact validLow (by omega) (by omega)
    · rw [trapBig hu huj (by omega),hf]
      exact radix_ok hm (hm.trans hb)
  exact trapFails hp hb hu huj hjn (by omega) hr (hb.trans hf.ge) ((hd K hs).mpr ht)

theorem schedule_iff (hp : p.Prime) (hb : p ≤ b)
    (h1 : (d+1)*(p-1) < b) (h2 : b ≤ (d+2)*(p-1)) :
    Detects b p n Q ↔ Schedule d n Q :=
  ⟨needSpacing hp hb h1 h2,sufficesSchedule hp hb h1⟩

end PartialSums
