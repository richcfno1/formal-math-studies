import Columns
import Slopes

namespace Rainbow

def roll (q : ℤ) (c : Col) :=
  if q%5=0 then c else if q%5=1 then turn c else if q%5=2 then turn (turn c)
  else if q%5=3 then turn (turn (turn c)) else turn (turn (turn (turn c)))

theorem rollStep (q : ℤ) (c : Col) : roll (q+1) c=turn (roll q c) := by
  unfold roll
  split_ifs <;> first | rfl | exact (five c).symm | omega

def pack (k : ℕ) (e : ℤ) (c : Col) (i : ℤ) :=
  roll (i/k) (if i%k=k-1 then c else tile (i%k*e))

variable {k : ℕ} {e : ℤ} {c : Col} {F : ℤ → Col}

theorem packTwist (hk : 4 ≤ k) (e : ℤ) (c : Col) : Twist k (pack k e c) := by
  intro i
  unfold pack
  rw [Int.add_emod_right,Int.add_ediv_of_dvd_right (dvd_refl _),
      Int.ediv_self (by omega),rollStep]

theorem standard (e : ℤ) (c : Col) (i : ℤ) (l : 0 ≤ i) (r : i+1 < k) :
    pack k e c i=tile (i*e) := by
  unfold pack
  rw [Int.ediv_eq_zero_of_lt l (by omega),Int.emod_eq_of_lt l (by omega),
    ite_eq_right (by omega)]
  rfl

theorem last (hk : 4 ≤ k) (e : ℤ) (c : Col) : pack k e c (k-1)=c := by
  unfold pack
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega),
    ite_eq_left rfl]
  rfl

theorem reduceLegal (hk : 4 ≤ k) (p : Twist k F)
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

def ready (j e : ℤ) (c : Col) := okay (tile (j-e)) (tile j) c ∧
  okay (tile j) c (tile 2) ∧ okay c (tile 2) (tile (e+2))

instance (j e : ℤ) (c : Col) : Decidable (ready j e c) := by unfold ready; infer_instance

theorem packLegal (hk : 4 ≤ k) (d : Direction e) (r : ready ((k-2)*e) e c) :
    Legal k (pack k e c) := by
  have p := packTwist hk e c
  have A := p 0
  rw [zero_add,standard e c 0 (by omega) (by omega),zero_mul,turn_tile,zero_add] at A
  have B := p 1
  rw [add_comm (1:ℤ),standard e c 1 (by omega) (by omega),one_mul,turn_tile] at B
  apply reduceLegal hk p
  intro i l b
  by_cases w : i=k
  · subst i
    rw [A,B,last hk]
    exact r.2.2
  by_cases y : i=k-1
  · subst i
    rw [last hk,sub_add_cancel,A,standard e c (k-1-1) (by omega) (by omega),
      show (k:ℤ)-1-1=k-2 by omega]
    exact r.2.1
  by_cases z : i=k-2
  · subst i
    rw [show (k:ℤ)-2+1=k-1 by omega,last hk,
        standard e c (k-2) (by omega) (by omega),
        standard e c (k-2-1) (by omega) (by omega),
        show (k-2-1)*e=(k-2)*e-e by ring]
    exact r.1
  rw [standard e c (i-1) (by omega) (by omega),standard e c i (by omega) (by omega),
      standard e c (i+1) (by omega) (by omega),sub_mul,one_mul,add_mul,one_mul]
  exact validTile _ e d

theorem construction (hk : 4 ≤ k) (j e : ℤ) (c : Col) (d : Direction e)
    (a : ((k-2)*e)%10=j%10) (r : ready j e c) :
    Attains k (4*(k-1)+cost c) := by
  have t : ready ((k-2)*e) e c := by
    unfold ready at *
    rw [sameTile a,sameTile (i:=(k-2)*e-e) (j:=j-e) (by omega)]
    exact r
  apply columns.mpr
  refine ⟨_,packLegal hk d t,?_⟩
  unfold window
  dsimp only
  conv_lhs =>
    arg 1
    rw [show k=k-1+1 by omega]
  rw [Finset.sum_range_succ,zero_add,Nat.cast_sub (by omega),Nat.cast_one,last hk]
  have s : (∑ i ∈ Finset.range (k-1), cost (pack k e c (0+i))) =
      ∑ _ ∈ Finset.range (k-1), (4:ℕ) := by
    apply Finset.sum_congr rfl
    intro i t
    have := Finset.mem_range.mp t
    rw [standard e c _ (by omega) (by omega),tile_cost]
  rw [s]
  simp [mul_comm]

end Rainbow
