import Runs

namespace Singleton

def roll (q : ℤ) (c : Col) :=
  if q%6=0 then c else if q%6=1 then turn c else if q%6=2 then turn (turn c)
  else if q%6=3 then turn (turn (turn c)) else if q%6=4 then turn (turn (turn (turn c)))
  else turn (turn (turn (turn (turn c))))

theorem rollStep (q : ℤ) (c : Col) : roll (q+1) c=turn (roll q c) := by
  unfold roll
  split_ifs <;> first | rfl | exact (six c).symm | omega

def extendWord (k : ℕ) (v : ℤ → Col) (i : ℤ) := roll (i/k) (v (i%k))

variable {k : ℕ} {F : ℤ → Col}

theorem extendTwist (hk : 1 ≤ k) (v : ℤ → Col) : Twist k (extendWord k v) := by
  intro i
  unfold extendWord
  rw [Int.add_emod_right,Int.add_ediv_of_dvd_right (dvd_refl _),
      Int.ediv_self (by omega),rollStep]

theorem reduceLegal (hk : 1 ≤ k) (p : Twist k F)
    (h : ∀ i : ℤ, 1 ≤ i → i ≤ k → okay (F (i-1)) (F i) (F (i+1))) : Legal k F := by
  let Q (j : ℤ) := okay (F (j-1)) (F j) (F (j+1))
  have a (j : ℤ) : Q (j+k) ↔ Q j := by
    dsimp [Q]
    rw [show j+k-1=j-1+k by omega,show j+k+1=j+1+k by omega,p,p,p,turn_ok]
  have b (j z : ℤ) : Q (j+k*z) ↔ Q j := by
    induction z using Int.induction_on with
    | zero => simp
    | succ i t => rw [show j+k*((i:ℤ)+1)=j+k*i+k by ring,a,t]
    | pred i t =>
      rw [←a (j+k*(-(i:ℤ)-1)),show j+k*(-(i:ℤ)-1)+k=j+k*(-(i:ℤ)) by ring,t]
  refine ⟨p,?_⟩
  intro i
  have l := Int.emod_nonneg (i-1) (show (k:ℤ) ≠ 0 by omega)
  have r := Int.emod_lt_of_pos (i-1) (show (0:ℤ) < k by omega)
  have v := (b ((i-1)%k+1) ((i-1)/k)).mpr (h _ (by omega) (by omega))
  rw [show (i-1)%k+1+k*((i-1)/k)=i by have := Int.emod_add_mul_ediv (i-1) k; omega] at v
  exact v

def patchA : Col := ⟨![3,1,1,1,2,1],![0,2,0,3,0,1]⟩

def patchB : Col := ⟨![1,3,1,1,1,2],![1,0,2,0,3,0]⟩

def block (k : ℕ) (i : ℤ) := if i=k-1 then patchB else if i=k-2 then patchA else tile true i

def pack (k : ℕ) := extendWord k (block k)

theorem packStep (i : ℤ) (l : 0 ≤ i) (r : i < k) :
    pack k i=block k i := by
  unfold pack extendWord
  rw [Int.ediv_eq_zero_of_lt l r,Int.emod_eq_of_lt l r]
  rfl

theorem standard (i : ℤ) (l : 0 ≤ i) (r : i+2 < k) :
    pack k i=tile true i := by
  rw [packStep i l (by omega),block,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem last (hk : 4 ≤ k) : pack k (k-1)=patchB ∧ pack k (k-2)=patchA := by
  rw [packStep _ (by omega) (by omega),packStep _ (by omega) (by omega)]
  simp [block]

theorem packLegal (hk : 4 ≤ k) (m : k%6=3) : Legal k (pack k) := by
  have p : Twist k (pack k) := extendTwist (by omega) _
  have A := p 0
  rw [zero_add,standard 0 (by omega) (by omega),turn_tile,zero_add] at A
  have B := p 1
  rw [add_comm (1:ℤ),standard 1 (by omega) (by omega),turn_tile] at B
  obtain ⟨X,Y⟩ := last hk
  apply reduceLegal (by omega) p
  intro i l b
  by_cases w : i=k
  · subst i
    rw [A,B,X]
    decide +kernel
  by_cases y : i=k-1
  · subst i
    rw [X,sub_add_cancel,A,show (k:ℤ)-1-1=k-2 by omega,Y]
    decide +kernel
  by_cases z : i=k-2
  · subst i
    rw [show (k:ℤ)-2+1=k-1 by omega,X,Y,standard _ (by omega) (by omega),
        sameTile (j:=0) (by omega)]
    decide +kernel
  by_cases v : i=k-3
  · subst i
    rw [show (k:ℤ)-3+1=k-2 by omega,Y,standard _ (by omega) (by omega),
        standard _ (by omega) (by omega),sameTile (i:=(k:ℤ)-3-1) (j:=-1) (by omega),
        sameTile (i:=(k:ℤ)-3) (j:=0) (by omega)]
    decide +kernel
  rw [standard (i-1) (by omega) (by omega),standard i (by omega) (by omega),
      standard (i+1) (by omega) (by omega)]
  exact eligible (Or.inl rfl)

theorem construction (hk : 4 ≤ k) (m : k%6=3) : Attains k (6*k+6) := by
  apply columns.mpr
  refine ⟨_,packLegal hk m,?_⟩
  unfold window
  dsimp only
  conv_lhs =>
    arg 1
    rw [show k=k-2+1+1 by omega]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,zero_add,zero_add,
    Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_ofNat,
    show (k:ℤ)-2+1=k-1 by omega,(last hk).1,(last hk).2,
    show cost patchA=9 by rfl,show cost patchB=9 by rfl]
  have s : (∑ i ∈ Finset.range (k-2), cost (pack k (0+i))) =
      ∑ _ ∈ Finset.range (k-2), (6:ℕ) := by
    apply Finset.sum_congr rfl
    intro i t
    have := Finset.mem_range.mp t
    rw [standard _ (by omega) (by omega),tile_cost]
  rw [s]
  simp
  omega

def example3 (i : ℤ) : Col :=
  if i=0 then ⟨![0,0,3,0,0,2],![1,1,0,2,3,0]⟩ else
  if i=1 then ⟨![2,2,0,3,1,0],![0,3,2,0,1,1]⟩ else
  ⟨![3,0,1,2,0,3],![0,1,1,0,3,2]⟩

theorem smallUpper : Attains 3 22 := by
  apply columns.mpr
  refine ⟨extendWord 3 example3,reduceLegal (by decide) (extendTwist (by decide) _) ?_,?_⟩
  · intro i a b
    interval_cases i <;> decide +kernel
  norm_num [window,Finset.sum_range_succ]
  rfl

end Singleton
