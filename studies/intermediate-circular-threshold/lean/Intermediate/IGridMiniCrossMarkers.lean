import Intermediate.IGridMiniRegular

namespace IGrid.MiniCrossing
open Grid
variable {m A h : Nat}

theorem see_first (sh : Shape m A h) (j : Nat) :
    ∃ a u, a≤A-6*m+5 ∧ u<m ∧ col A (j+a)=6*u+1 := by
  have := sh.min
  have := sh.low
  have := sh.high
  have := col_lt j (by omega : 0<A)
  by_cases hx : col A j < 1
  · refine ⟨col A j+A-(6*(m-1)+1),m-1,by omega,by omega,?_⟩
    exact see_col (by omega) (by omega) (by omega)
  let u := min ((col A j-1)/6) (m-1)
  refine ⟨col A j-(6*u+1),u,by unfold u;omega,by unfold u;omega,?_⟩
  unfold u
  exact see_col (by omega) (by omega) (by omega)

private theorem two_pairs (sh : Shape m A h) (j : Nat) :
    ∃ a b u v, a+6≤b ∧ b<25 ∧ u+1<m ∧ v+1<m ∧
      col A (j+a) = 6*u+3 ∧ col A (j+b)=6*v+3 := by
  have := sh.min
  have := sh.low
  have := sh.high
  have := col_lt j (by omega : 0<A)
  by_cases hx : col A j < 3
  · refine ⟨col A j+A-(6*(m-2)+3),col A j+A-(6*(m-3)+3),
      m-2,m-3,by omega,by omega,by omega,by omega,?_,?_⟩ <;>
      exact see_col (by omega) (by omega) (by omega)
  by_cases hy : col A j < 9
  · refine ⟨col A j-3,col A j+A-(6*(m-2)+3),0,m-2,
      by omega,by omega,by omega,by omega,?_,?_⟩ <;>
      exact see_col (by omega) (by omega) (by omega)
  let u := min ((col A j-3)/6) (m-2)
  refine ⟨col A j-(6*u+3),col A j-(6*(u-1)+3),u,u-1,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold u
  all_goals first | omega | exact see_col (by omega) (by omega) (by omega)

private theorem either_fit (i a b c : Nat)
    (h : a+c ≤ b) (l : b+c < A) : c ≤ col A (i+a) ∨ c ≤ col A (i+b) := by
  have t := col_move (i+a) (b-a) (by omega : b-a<A)
  rw [show i+a+(b-a)=i+b by omega] at t
  omega

theorem find_pair (sh : Shape m A h) (ha : 50≤A) (i j : Nat) :
    ∃ a u, a<25 ∧ u+1<m ∧ 2 ≤ col A (i+a) ∧ col A (j+a)=6*u+3 := by
  obtain ⟨a,b,u,v,ab,bl,hu,hv,au,bv⟩ := two_pairs sh j
  rcases either_fit (A:=A) i a b 2 (by omega) (by omega) with h|h
  · exact ⟨a,u,by omega,hu,h,au⟩
  · exact ⟨b,v,bl,hv,h,bv⟩

theorem find_triple (sh : Shape m A h) (ha : 50≤A) (i j : Nat) :
    ∃ a u, a<25 ∧ u+1<m ∧ 4 ≤ col A (i+a) ∧ col A (j+a)=6*u+5 := by
  have := sh.low
  have raiseCol (a u : Nat) (hu : u+1<m) (hc : col A (j+2+a) = 6*u+3) :
      col A (j+a) = 6*u+5 := by
    have := col_move (j+a) 2 (by omega : 2<A)
    rw [Nat.add_right_comm] at hc
    omega
  obtain ⟨a,b,u,v,ab,bl,hu,hv,au,bv⟩ := two_pairs sh (j+2)
  rcases either_fit (A:=A) i a b 4 (by omega) (by omega) with h|h
  · exact ⟨a,u,by omega,hu,h,raiseCol _ _ hu au⟩
  · exact ⟨b,v,bl,hv,h,raiseCol _ _ hv bv⟩

theorem wt_le (mask : Nat → Nat → Bool) (u a d : Nat) : weight mask u a d ≤ d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [weight];split <;> omega

end IGrid.MiniCrossing
