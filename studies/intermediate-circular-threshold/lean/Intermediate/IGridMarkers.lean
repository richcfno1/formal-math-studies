import Intermediate.IGridGuards

/-! Choosing odd columns for the ordinary and exceptional comparisons. -/
namespace IGrid
open Grid
variable {m A h : Nat}

theorem col_move (j v : Nat) (hv : v < A) :
    col A (j+v)+v = col A j ∨ col A (j+v)+v = col A j + A := by
  have e := offset j 0 v hv
  simp only [Nat.mul_zero,Nat.add_zero] at e
  omega

theorem see_col {y j v : Nat} (hy : y < A) (hv : v < A)
    (eq : y+v=col A j ∨ y+v=col A j+A) :
    col A (j+v) = y := by
  have e := col_move j v hv
  have a := col_lt (j+v) (by omega : 0<A)
  omega

theorem within_row (j y : Nat) (hy : y<A) :
    ∃ a, a<A ∧ col A (j+a) = y := by
  have := col_lt j (by omega : 0<A)
  by_cases hk : y ≤ col A j
  · exact ⟨col A j-y,by omega,see_col hy (by omega) (by omega)⟩
  · exact ⟨col A j+A-y,by omega,see_col hy (by omega) (by omega)⟩

theorem see_first (sh : Shape m A h) (j : Nat) :
    ∃ a u, a<19 ∧ u+1 < m ∧ col A (j+a)=6*u+1 := by
  have := sh.min
  have := sh.low
  have := sh.high
  have := col_lt j (by omega : 0<A)
  by_cases hx : col A j < 1
  · refine ⟨col A j+A-(6*(m-2)+1),m-2,by omega,by omega,?_⟩
    exact see_col (by omega) (by omega) (by omega)
  let u := min ((col A j-1)/6) (m-2)
  refine ⟨col A j-(6*u+1),u,by unfold u; omega,by unfold u; omega,?_⟩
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

private theorem two_triples (sh : Shape m A h) (ha : 240≤A) (j : Nat) :
    ∃ a b u v, a+12≤b ∧ b<37 ∧ u+1<m ∧ v+1<m ∧ u%2=0 ∧ v%2=0 ∧
      col A (j+a) = 6*u+5 ∧ col A (j+b)=6*v+5 := by
  have := sh.low
  have := sh.high
  have := col_lt j (by omega : 0<A)
  let w := (m-2)/2
  by_cases hx : col A j < 5
  · refine ⟨col A j+A-(12*w+5),col A j+A-(12*(w-1)+5),
      2*w,2*(w-1),?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals unfold w
    all_goals first | omega | exact see_col (by omega) (by omega) (by omega)
  by_cases hy : col A j < 17
  · refine ⟨col A j-5,col A j+A-(12*w+5),0,2*w,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try unfold w
    all_goals first | omega | exact see_col (by omega) (by omega) (by omega)
  let u := min ((col A j-5)/12) w
  refine ⟨col A j-(12*u+5),col A j-(12*(u-1)+5),2*u,2*(u-1),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold u w
  all_goals first | omega | exact see_col (by omega) (by omega) (by omega)

private theorem either_fit (i a b c : Nat)
    (h : a+c ≤ b) (l : b+c < A) : c ≤ col A (i+a) ∨ c ≤ col A (i+b) := by
  have t := col_move (i+a) (b-a) (by omega : b-a<A)
  rw [show i+a+(b-a)=i+b by omega] at t
  omega

theorem find_pair (sh : Shape m A h) (ha : 240≤A) (i j : Nat) :
    ∃ a u, a<25 ∧ u+1<m ∧ 2 ≤ col A (i+a) ∧ col A (j+a)=6*u+3 := by
  obtain ⟨a,b,u,v,ab,bl,hu,hv,au,bv⟩ := two_pairs sh j
  rcases either_fit (A:=A) i a b 2 (by omega) (by omega) with h|h
  · exact ⟨a,u,by omega,hu,h,au⟩
  · exact ⟨b,v,bl,hv,h,bv⟩

theorem find_triple (sh : Shape m A h) (ha : 240≤A) (i j : Nat) :
    ∃ a u, a<37 ∧ u+1<m ∧ u%2=0 ∧ 4 ≤ col A (i+a) ∧ col A (j+a)=6*u+5 := by
  obtain ⟨a,b,u,v,ab,bl,hu,hv,eu,ev,au,bv⟩ := two_triples sh ha j
  rcases either_fit (A:=A) i a b 4 (by omega) (by omega) with h|h
  · exact ⟨a,u,by omega,hu,eu,h,au⟩
  · exact ⟨b,v,bl,hv,ev,h,bv⟩


theorem even_hit (sh : Shape m A h) (ha : 240≤A) (i : Nat) :
    ∃ a u, a<25 ∧ u<m ∧ u%2=0 ∧ col A (i+a)=6*u+3 := by
  have := sh.low
  have := sh.high
  have := col_lt i (by omega : 0<A)
  let w := (m-1)/2
  by_cases hx : col A i < 3
  · refine ⟨col A i+A-(12*w+3),2*w,?_,?_,?_,?_⟩
    all_goals unfold w
    all_goals first | omega | exact see_col (by omega) (by omega) (by omega)
  let u := min ((col A i-3)/12) w
  refine ⟨col A i-(12*u+3),2*u,?_,?_,?_,?_⟩
  all_goals unfold u w
  all_goals first | omega | exact see_col (by omega) (by omega) (by omega)

theorem four_hit (sh : Shape m A h) (ha : 240≤A) (i : Nat) :
    ∃ a u, a ≤ A/2+14 ∧ u<m ∧ (u=1 ∨ u=2*(m/4)+1) ∧ col A (i+a)=6*u+3 := by
  have := sh.low
  have := sh.high
  have := col_lt i (by omega : 0<A)
  by_cases hx : col A i < 9
  · refine ⟨col A i+A-(12*(m/4)+9),2*(m/4)+1,by omega,by omega,.inr rfl,?_⟩
    exact see_col (by omega) (by omega) (by omega)
  by_cases hy : col A i < 12*(m/4)+9
  · refine ⟨col A i-9,1,by omega,by omega,.inl rfl,?_⟩
    exact see_col (by omega) (by omega) (by omega)
  refine ⟨col A i-(12*(m/4)+9),2*(m/4)+1,by omega,by omega,.inr rfl,?_⟩
  exact see_col (by omega) (by omega) (by omega)

end IGrid
