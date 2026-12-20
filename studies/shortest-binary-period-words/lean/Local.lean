import Words
namespace Borders
open scoped Classical

variable {w v l l' r r' : Word} {n k i : Nat}

theorem pack (w : Word) (n : Nat) :
    ∃ x<2^n, ∀ i<n, Nat.testBit x i = w i := by
  induction n generalizing w with
  | zero => exact ⟨0,by decide,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ n ih =>
    obtain ⟨x,h,e⟩ := ih (fun i => w (i+1))
    have b : (w 0).toNat ≤ 1 := by cases w 0 <;> decide
    refine ⟨2*x+(w 0).toNat,by rw [Nat.pow_succ];omega,?_⟩
    rintro (_|i) hi
    · rw [Nat.testBit_zero]
      cases t : w 0 <;> simp [Bool.toNat]
    · rw [Nat.testBit_succ,show (2*x+(w 0).toNat)/2=x by omega]
      exact e i (by omega)

theorem hit_congr (u : ∀ i<k, l i=l' i) (z : ∀ i<k, r i=r' i) :
    hit l r k = hit l' r' k := by
  apply Bool.eq_iff_iff.mpr
  rw [hit,hit,every_iff,every_iff]
  exact forall_congr' fun i => imp_congr_right fun h => by rw [u i h,z _ (by omega)]

theorem ends_congr (f : Nat → Bool) (u : ∀ i<k, l i=l' i) (z : ∀ i<k, r i=r' i) :
    ends l r f k = ends l' r' f k := by
  unfold ends
  rw [tally_eq,tally_eq]
  congr 1
  apply Finset.filter_congr
  intro i h
  rw [Finset.mem_range] at h
  rw [hit_congr (l':=l') (r':=r') (fun _ m => u _ (by omega)) (fun _ m => z _ (by omega))]

theorem weight_congr (u : ∀ i<2, l i=l' i) (z : ∀ i<2, r i=r' i) :
    weight l r = weight l' r' := by
  unfold weight same dub
  rw [u 0 (by decide),u 1 (by decide),z 0 (by decide),z 1 (by decide)]

theorem offset_congr (u : ∀ i<2, l i=l' i) (z : ∀ i<2, r i=r' i) :
    offset l r = offset l' r' := by
  unfold offset same dub
  rw [u 0 (by decide),u 1 (by decide),z 0 (by decide),z 1 (by decide)]

theorem count_congr (u : ∀ i<n, w i=v i) : count w n=count v n := by
  unfold count periods
  congr 1
  apply Finset.filter_congr
  intro i _
  exact and_congr_right fun _ => forall_congr' fun j =>
    imp_congr_right fun h => by rw [u j (by omega),u _ h]

def checkFree (w : Word) (n : Nat) (proper : Bool) :=
  every (fun j =>
    let d := j+1
    if proper && decide (2*d+1=n) then true
    else every (fun i => !(every (fun t => w (i+t)==w (i+d+t)) (d+1))) (n-2*d)) (n/2)

theorem near_check (h : Near w n) (u : ∀ i<n, v i=w i) : checkFree v n true := by
  apply every_iff.mpr
  intro j _
  dsimp
  split
  · rfl
  rename_i t
  simp only [Bool.true_and,decide_eq_true_eq] at t
  apply every_iff.mpr
  intro i hi
  rw [Bool.not_eq_true']
  by_contra e
  have c := every_iff.mp (Bool.eq_true_of_not_eq_false e)
  apply t
  have b : Copy w i (j+1) := by
    intro a ha
    rw [← u (i+a) (by omega),←u (i+(j+1)+a) (by omega)]
    exact beq_iff_eq.mp (c a (by omega))
  have := h i (j+1) (by omega) (by omega) b
  omega

theorem free_of_check (t : checkFree w n false) : Free w n := by
  rintro i (_|d) a hi f
  · omega
  have c := every_iff.mp t d (by omega)
  dsimp at c
  have q := every_iff.mp c i (by omega)
  have s : every (fun j => w (i+j)==w (i+(d+1)+j)) (d+1+1) := by
    apply every_iff.mpr
    exact fun j r => beq_iff_eq.mpr (f j (by omega))
  simp [s] at q

def mini (n : Nat) (w : Word) :=
  let p := ends w (rhs w n) (fun _ => true) (n-1)
  if n<6 then decide (p≤2)
  else decide (17*4^p*weight w (rhs w n)+offset w (rhs w n) ≤ 96*n)

def samples (n : Nat) :=
  every (fun x => !(checkFree (Nat.testBit x) n true) || mini n (Nat.testBit x)) (2^n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem small_checked : every samples 12 := by decide +kernel

theorem small (h : Near w n) (l : n<12) :
    (n<6 → count w n ≤ 2) ∧ (6≤n → Bound w n) := by
  by_cases hn : 0<n
  · obtain ⟨x,b,r⟩ := pack w n
    have f := every_iff.mp (every_iff.mp small_checked n l) x b
    have q := near_check h r
    rw [q] at f
    have u : mini n (Nat.testBit x) := f
    unfold mini at u
    dsimp at u
    rw [← direct hn,count_congr r] at u
    constructor
    · intro t
      rw [ite_eq_left t] at u
      exact of_decide_eq_true u
    · intro t
      rw [ite_eq_right (by omega)] at u
      have a : ∀ i<2, Nat.testBit x i=w i := fun _ hi => r _ (by omega)
      have z : ∀ i<2, rhs (Nat.testBit x) n i=rhs w n i := fun _ _ => r _ (by omega)
      rw [weight_congr a z,offset_congr a z] at u
      unfold Bound
      exact of_decide_eq_true u
  · have e : n=0 := by omega
    simp [e,count,periods]

end Borders
