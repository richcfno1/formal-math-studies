import Capacity
import Columns

namespace Rainbow

def low (c : Col) := 4-cost c
def high (c : Col) := cost c-4

def loss (F : ℤ → Col) (i : ℤ) := high (F (i-1))+high (F (i+1))-3*low (F i)

variable {k : ℕ} {F : ℤ → Col} {f : ℤ → ℕ}

theorem slide (p : ∀ i, f (i+k)=f i) (s : ℤ) : window k f (s+1)=window k f s := by
  have a := Finset.sum_range_succ (fun i : ℕ => f (s+i)) k
  have b := Finset.sum_range_succ' (fun i : ℕ => f (s+i)) k
  rw [b] at a
  have z : ∀ i : ℕ, s+(↑(i+1 : ℕ) : ℤ)=s+1+i := fun i => by omega
  simp only [z,Nat.cast_zero,add_zero,p] at a
  exact Nat.add_right_cancel a

theorem same (p : ∀ i, f (i+k)=f i) (s : ℤ) : window k f s=window k f 0 := by
  induction s using Int.induction_on with
  | zero => rfl
  | succ j h => rw [slide p,h]
  | pred j h =>
    rw [←slide p,sub_add_cancel,h]

theorem zeroWindow {s i : ℤ} (h : window k f s=0) (a : s ≤ i) (b : i < s+k) :
    f i=0 := by
  have l : (i-s).toNat ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h _ l
  rwa [show s+(↑(i-s).toNat:ℤ)=i by omega] at t

theorem straight (hk : 1 ≤ k) (p : ∀ i, f (i+k)=f i) (h : window k f 0=0) (i : ℤ) :
    f i=0 := zeroWindow ((same p i).trans h) (by omega) (by omega)

theorem chooseOrigin (hk : 1 ≤ k) (p : ∀ i, f (i+k)=f i) (h : window k f 0 ≤ 1) :
    ∃ s : ℤ, ∀ i : ℤ, 0 ≤ i → i+1 < k → f (s+i)=0 := by
  by_cases w : ∃ i, 0 < f i
  · obtain ⟨i,l⟩ := w
    have t := (same p (i+1)).le.trans h
    unfold window at t
    rw [show k=k-1+1 by omega,Finset.sum_range_succ,
      show i+1+(↑(k-1:ℕ):ℤ)=i+k by omega,p] at t
    have q : window (k-1) f (i+1)=0 := by unfold window; omega
    exact ⟨i+1,fun j a b => zeroWindow q (by omega) (by omega)⟩
  push Not at w
  exact ⟨0,fun i _ _ => Nat.eq_zero_of_le_zero (w _)⟩

theorem loss_eq (h : Legal k F) (i : ℤ) :
    loss F i + 3*low (F i)=high (F (i-1))+high (F (i+1)) := by
  have a := relation (h.2 (i-1)).1
  have b := relation (h.2 (i+1)).1
  have c := relation (h.2 i).1
  have z := outsideBound (h.2 i).2
  unfold loss low high
  omega

theorem balance (h : Legal k F) :
    window k (loss F) 0 + 3*window k (fun i => low (F i)) 0 =
      2*window k (fun i => high (F i)) 0 := by
  let f : ℤ → ℕ := fun i => high (F i)
  have p : ∀ i, f (i+k)=f i := by intro i; simp [f,high,h.1 i,turn_cost]
  have z : window k (loss F) 0 + 3*window k (fun i => low (F i)) 0 =
      window k f (-1)+window k f 1 := by
    unfold window
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [loss_eq h,show (0:ℤ)+i-1= -1+i by omega,show (0:ℤ)+i+1=1+i by omega]
  rw [z,same p (-1),same p 1,two_mul]

theorem budget
    (w : window k (fun i => cost (F i)) 0 ≤ 4*k+1) :
    window k (fun i => high (F i)) 0 ≤ window k (fun i => low (F i)) 0 + 1 := by
  have t : window k (fun i => high (F i)) 0 + 4*k =
       window k (fun i => low (F i)) 0 + window k (fun i => cost (F i)) 0 := by
    unfold window
    rw [show 4*k=∑ _ ∈ Finset.range k, (4:ℕ) by simp [mul_comm],
      ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [high,low]
    omega
  omega

theorem pairBound (hk : 3 ≤ k) (p : ∀ i, f (i+k)=f i) (i : ℤ) :
    f (i-1)+f (i+1) ≤ window k f 0 := by
  rw [←same p (i-1)]
  have a : window k f (i-1) =
      window (k-3) f (i+2) + f (i+1) + f i + f (i-1) := by
    unfold window
    rw [show k=k-3+1+1+1 by omega,Finset.sum_range_succ',Finset.sum_range_succ',
      Finset.sum_range_succ',show k-3+1+1+1-3=k-3 by omega]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    congr 3
    · apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega
    · congr 1
      omega
    · omega
  omega

theorem beside (h : Legal k F) (e : ∀ i, loss F i=0)
    (i : ℤ) (z : cost (F i)=3) :
    2 ≤ high (F (i-1)) ∧ 2 ≤ high (F (i+1)) := by
  have Z := (relation (h.2 i).1).2.1 z
  have aux (j l : ℤ) (r : 10 ≤ total (F l).x+total (F i).x+cost (F j)+total (F j).x)
      (a : 3*low (F j)=high (F l)+high (F i))
      (b : high (F j) ≤ 3*low (F l)) : 2 ≤ high (F j) := by
    have z1 := relation (h.2 j).1
    have z2 := relation (h.2 l).1
    unfold high low at a b
    unfold high
    have l7 : cost (F l) ≤ 7 := by omega
    have lmin : total (F l).x ≤ 6 := by
      have s := insideBound (h.2 l).1
      unfold cost at l7
      omega
    omega
  have E (j : ℤ) : 3*low (F j)=high (F (j-1))+high (F (j+1)) := by
    simpa only [e j,zero_add] using loss_eq h j
  constructor
  · apply aux (i-1) (i-1-1)
    · simpa using outsideBound (h.2 (i-1)).2
    · simpa using E (i-1)
    · rw [E,sub_add_cancel]
      omega
  apply aux (i+1) (i+1+1)
  · have r := outsideBound (h.2 (i+1)).2
    rw [add_sub_cancel_right] at r
    omega
  · rw [E,add_sub_cancel_right,add_comm]
  · rw [E,add_sub_cancel_right]
    omega

theorem regularRun (hk : 4 ≤ k) (h : Legal k F)
    (w : window k (fun i => cost (F i)) 0 ≤ 4*k+1) :
    (∀ i, cost (F i) ≤ 5) ∧ ∃ s : ℤ, ∀ i : ℤ, 0 ≤ i → i+1 < k → cost (F (s+i))=4 := by
  have p : ∀ i, high (F (i+k))=high (F i) := by intro i; simp [high,h.1 i,turn_cost]
  have t : ∀ i, loss F (i+k)=loss F i := by
    intro i
    unfold loss low
    rw [show i+k-1=i-1+k by omega,show i+k+1=i+1+k by omega,p,p,h.1,turn_cost]
  have a := balance h
  have b := budget w
  have high4 (i : ℤ) : 4 ≤ cost (F i) := by
    by_contra n
    have j := relation (h.2 i).1
    have L := pairBound (f:=fun r => high (F r)) (by omega) p i
    have A := loss_eq h i
    have B : low (F i)=1 := by unfold low; omega
    have Z : window k (loss F) 0=0 := by omega
    obtain ⟨U,V⟩ := beside h (straight (by omega) t Z) i (by omega)
    omega
  have H : window k (fun i => low (F i)) 0=0 := by
    unfold window
    apply Finset.sum_eq_zero
    intro i _
    exact Nat.sub_eq_zero_of_le (high4 _)
  have W : window k (fun i => high (F i)) 0 ≤ 1 := by omega
  obtain ⟨s,d⟩ := chooseOrigin (f:=fun r => high (F r)) (by omega) p W
  constructor
  · intro i
    have q := pairBound (f:=fun r => high (F r)) (by omega) p (i+1)
    rw [add_sub_cancel_right] at q
    dsimp only [high] at W q
    omega
  refine ⟨s,?_⟩
  intro i l r
  have x := d i l r
  have y := high4 (s+i)
  dsimp only [high] at x
  omega

end Rainbow
