import Limit.Lists

/-! Direct statement of Conjecture 5.4 of Badkobeh, Crochemore and Rao
(RAIRO 48 (2014), p. 429). Integers compare r/p to n/(n-1) exactly.
No finite bound on length or period appears in this definition. -/
namespace LimitWords
variable {n : Nat} {w : Stream n}

def Dejean {k : Nat} (u : Stream k) : Prop :=
  ∀ i r p, 0 < r → LeastPeriod (seg u i r) p → (k-1)*r ≤ k*p

def OnlyShortest {k : Nat} (u : Stream k) : Prop :=
  ∀ i r p, 0 < r → LeastPeriod (seg u i r) p → (k-1)*r = k*p → p = k-1

def Conjecture54 : Prop :=
  ∀ k : Nat, 5 ≤ k → ∃ u : Nat → Fin k, Dejean u ∧ OnlyShortest u

theorem Safe.bound (ok : Safe w) (hn : 5 ≤ n) (i r p : Nat)
    (hp : 0 < p) (pr : p ≤ r) (per : ∀ j, j+p < r → w (i+j) = w (i+p+j)) :
    (n-1)*r ≤ n*p ∧ ((n-1)*r = n*p → p = n-1) := by
  have ht : r-p ≤ cap (n-1) p := by
    apply Nat.le_of_not_lt
    intro bad
    exact ok i p hp (fun j hj => per j (by omega))
  have h := (allowed (by omega : 0 < n-1) hp).mp ht
  rw [Nat.mul_sub,Nat.sub_mul n 1 p,Nat.one_mul] at h
  have hle := Nat.mul_le_mul_left (n-1) pr
  rw [Nat.sub_mul n 1 p,Nat.one_mul] at hle
  have hn' := Nat.mul_le_mul_right p (show 1 ≤ n by omega)
  rw [Nat.one_mul] at hn'
  omega

theorem safe_iff (hn : 5 ≤ n) : Safe w ↔ Dejean w ∧ OnlyShortest w := by
  constructor
  · intro ok
    have strong (i r p : Nat) (_ : 0 < r) (h : LeastPeriod (seg w i r) p) :
        (n-1)*r ≤ n*p ∧ ((n-1)*r = n*p → p = n-1) := by
      have pr : p ≤ r := h.2 r ((seg_period ..).mpr ⟨by omega,fun j hj => by omega⟩)
      exact ok.bound hn i r p h.1.1 pr ((seg_period ..).mp h.1).2
    exact ⟨fun i r p hr h => (strong i r p hr h).1,
           fun i r p hr h => (strong i r p hr h).2⟩
  · rintro ⟨low,high⟩ i p hp eq
    let t := cap (n-1) p + 1
    have hr : 0 < p+t := by omega
    have rep : Period (seg w i (p+t)) p :=
      (seg_period ..).mpr ⟨hp,fun j hj => eq j (by unfold t at hj; omega)⟩
    obtain ⟨q,hq⟩ := least_exists _ (show 0 < (seg w i (p+t)).length by simpa)
    have le := hq.2 p rep
    have bound := low _ _ _ hr hq
    have b : (n-1)*(p+t) ≤ n*p := Nat.le_trans bound (Nat.mul_le_mul_left n le)
    have b' : (n-1)*(p+t) = n*p → p = n-1 := by
      intro e
      have same := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
        (Nat.le_antisymm (Nat.mul_le_mul_left n le) (by omega))
      subst q
      exact high _ _ _ hr hq e
    rw [Nat.mul_add,Nat.sub_mul n 1 p,Nat.one_mul] at b b'
    have hn' := Nat.mul_le_mul_right p (show 1 ≤ n by omega)
    rw [Nat.one_mul] at hn'
    have h := (allowed (a:=n-1) (t:=t) (by omega) hp).mpr (by omega)
    exact Nat.not_succ_le_self _ h

/-- Every window of n+2 letters already contains an equality factor.
This rules out a vacuous statement about the only possible period. -/
theorem attained (hn : 5 ≤ n) (ok : Safe w) (start : Nat) :
    ∃ i, start ≤ i ∧ i ≤ start+2 ∧ LeastPeriod (seg w i n) (n-1) := by
  obtain ⟨i,r,p,fit,hp,pr,eq,bad⟩ := lower_large n hn (fun j => w (start+j))
  have per : ∀ j, j+p < r → w (start+i+j) = w (start+i+p+j) := by
    intro j hj
    simpa only [Nat.add_assoc] using eq j hj
  have h := ok.bound hn _ _ _ hp pr per
  have he := Nat.le_antisymm h.1 bad
  have pe := h.2 he
  subst p
  rw [Nat.mul_comm n (n-1)] at he
  have re := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-1) he
  subst r
  refine ⟨start+i,by omega,by omega,(seg_period ..).mpr ⟨hp,per⟩,?_⟩
  intro q hq
  by_cases lt : q < n-1
  · have b := (ok.bound hn _ _ _ hq.1 (by omega : q ≤ n) ((seg_period ..).mp hq).2).1
    rw [Nat.mul_comm (n-1) n] at b
    exact Nat.le_of_mul_le_mul_left b (by omega)
  · omega

theorem within (hn : 5 ≤ n) (ok : Safe w) (i j : Nat) (lt : i < j)
    (eq : w i = w j) : n-1 ≤ j-i := by
  have b := (ok.bound hn i (j-i+1) (j-i) (by omega) (by omega) (by
    intro t ht
    rw [show i+t=i by omega, show i+(j-i)+t=j by omega]
    exact eq)).1
  rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul] at b
  omega

/-- Each alphabet letter is used, even on every interval of size n+1. -/
theorem all_letters (hn : 5 ≤ n) (ok : Safe w) (start : Nat) (v : Fin n) :
    ∃ i, start ≤ i ∧ i ≤ start+n ∧ w i = v := by
  have chooseWindow : ∃ b, start ≤ b ∧ b ≤ start+1 ∧ w b ≠ w (b+(n-1)) := by
    by_cases e : w start = w (start+(n-1))
    · refine ⟨start+1,by omega,by omega,?_⟩
      intro e'
      apply ok start (n-1) (by omega)
      intro j hj
      have cap1 : cap (n-1) (n-1) = 1 := by
        simp [cap,Nat.div_self (show 0 < n-1 by omega)]
      rw [cap1] at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact e
      · rwa [Nat.add_right_comm]
    · exact ⟨start,by omega,by omega,e⟩
  obtain ⟨b,lo,hi,ne⟩ := chooseWindow
  have inj : ∀ x y : Fin n, x.val < y.val → w (b+x.val) ≠ w (b+y.val) := by
    intro x y lt eq
    have big := within hn ok (b+x.val) (b+y.val) (by omega) eq
    rw [show x.val=0 by omega,show y.val=n-1 by omega,Nat.add_zero] at eq
    exact ne eq
  obtain ⟨x,h⟩ := cover (fun z => w (b+z.val)) inj v
  exact ⟨b+x.val,by omega,by omega,h⟩

end LimitWords
