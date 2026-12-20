import Long

namespace Singleton

variable {F : ℤ → Col} {u v q : Col}

theorem square : ∀ a b c d e f g : Ink, covered 0 a b c → covered 0 d e c →
    covered 0 b e f → covered 0 g f d → a ≠ g → False := by decide +kernel

def down (r : Fin 6) := (![5,0,1,2,3,4] : Fin 6 → Fin 6) r
def up (r : Fin 6) := (![1,2,3,4,5,0] : Fin 6 → Fin 6) r

theorem rv (x : Row) (r : Fin 6) : rev x r=x (down r) := by fin_cases r <;> rfl

theorem rt (x : Row) (r : Fin 6) : rot x r=x (up r) := by fin_cases r <;> rfl

theorem sides {s : Bool} {i : ℤ} {r : Fin 6} (y : q.y=(tile s i).y)
    (x : fits (tile s i).x q.x) (e : q.x r=0) :
    covered 0 (q.x (down r)) (q.x (up r)) (q.y r) := by
  have t : (tile s i).x r=0 := by by_contra n; exact n ((x r n).symm.trans e)
  have H : ∀ a j l, (phase a j).x l=0 →
      covered 0 ((phase a j).x (down l)) ((phase a j).x (up l)) ((phase a j).y l) := by
    decide +kernel
  have h := H s (idx i) r t
  rw [x _ (covered_triple h).2.2.2.1,x _ (covered_triple h).2.2.2.2.1,y]
  exact h

theorem localBlock (h : Legal 3 F) (i : ℤ) (p : total (F i).y=3)
    (r : Fin 6) (e : (F i).x r=0) (d : (F (i-1)).y r=0) :
    (F (i-1)).x (down r) ≠ 0 ∨ (F (i-1)).x (up r) ≠ 0 := by
  by_contra! n
  obtain ⟨s,j,Y,X⟩ := core (h.2 i).1 p
  have a := sides Y X e
  have b := (h.2 i).2 r
  rw [e] at b
  have c := covered_symm ((h.2 (i-1)).2 (up r))
  have z := h.1 (i-1-1)
  rw [show i-1-1+(↑(3:ℕ):ℤ)=i+1 by omega] at z
  rw [n.2,sub_add_cancel,←rt (F (i-1-1)).x r,
      ←show (F (i+1)).x=rot (F (i-1-1)).x from congrArg Col.x z] at c
  have f := (h.2 (i-1)).1 r
  rw [d,rv,rt] at f
  have g := (h.2 (i-1)).2 (down r)
  rw [n.1,sub_add_cancel] at g
  exact square _ _ _ _ _ _ _ a b c f (covered_triple g).2.2.1

def spoke (c : Col) (r : Fin 6) := mass (c.x r)+mass (c.y r)

theorem minSpoke (h : inside u) (r) : 1 ≤ spoke u r := by
  rw [spoke,add_comm]
  exact (covered_pos (h r)).2.2

theorem charge (h : Legal 3 F) (i : ℤ) (p : total (F i).y=3) (r : Fin 6) :
    4 ≤ mass ((F i).x r) + spoke (F (i-1)) r + spoke (F (i-1)) (down r) +
      spoke (F (i-1)) (up r) := by
  have A := minSpoke (h.2 (i-1)).1 r
  have B := minSpoke (h.2 (i-1)).1 (down r)
  have C := minSpoke (h.2 (i-1)).1 (up r)
  by_cases e : (F i).x r=0
  · have X := covered_pos ((h.2 i).2 r)
    have Y := (h.2 (i-1)).1 r
    rw [rv,rt] at Y
    have Z := covered_pos Y
    by_cases g : (F (i-1)).y r=0
    · have x := localBlock h i p r e g
      unfold spoke at *
      have M : mass ((F i).x r)=0 := by rw [e]; rfl
      have N : mass ((F (i-1)).y r)=0 := by rw [g]; rfl
      rcases x with x|x <;> have := (mass_pos _).mpr x <;> omega
    have := (mass_pos _).mpr g
    unfold spoke at *
    omega
  have := (mass_pos _).mpr e
  omega

theorem parity {i : ℤ} {s : Bool} (x : fits (tile s i).x u.x) :
    mass (u.x 0)+mass (u.x 2)+mass (u.x 4)=3 ∨
    mass (u.x 1)+mass (u.x 3)+mass (u.x 5)=3 := by
  have H : ∀ a j, ((phase a j).x 0 ≠ 0 ∧ (phase a j).x 2 ≠ 0 ∧ (phase a j).x 4 ≠ 0) ∨
      ((phase a j).x 1 ≠ 0 ∧ (phase a j).x 3 ≠ 0 ∧ (phase a j).x 5 ≠ 0) := by decide +kernel
  have l (r) (e : (tile s i).x r ≠ 0) : mass (u.x r)=1 := by rw [x _ e,(mass_pos _).mpr e]
  rcases H s (idx i) with ⟨a,b,c⟩|⟨a,b,c⟩
  · left; rw [l _ a,l _ b,l _ c]
  right; rw [l _ a,l _ b,l _ c]

theorem spokeSum (w : Col) : cost w = spoke w 0 + spoke w 1 + spoke w 2 +
    spoke w 3 + spoke w 4 + spoke w 5 := by
  unfold cost total spoke
  omega

theorem tax (h : Legal 3 F) (i : ℤ) (p : total (F i).y=3) :
    21 ≤ cost (F i)+2*cost (F (i-1)) := by
  obtain ⟨s,j,_,t⟩ := core (h.2 i).1 p
  have y := parity t
  have H0 := charge h i p 0
  have J0 := minSpoke (h.2 (i-1)).1 0
  have H1 := charge h i p 1
  have J1 := minSpoke (h.2 (i-1)).1 1
  have H2 := charge h i p 2
  have J2 := minSpoke (h.2 (i-1)).1 2
  have H3 := charge h i p 3
  have J3 := minSpoke (h.2 (i-1)).1 3
  have H4 := charge h i p 4
  have J4 := minSpoke (h.2 (i-1)).1 4
  have H5 := charge h i p 5
  have J5 := minSpoke (h.2 (i-1)).1 5
  norm_num [up,down] at H0 H1 H2 H3 H4 H5
  rw [spokeSum (F (i-1)),cost,p,total]
  clear t
  rcases y with y | y
  · clear H0 H2 H4 J0 J2 J4
    omega
  clear H1 H3 H5 J1 J3 J5
  omega

theorem smallCase (h : Legal 3 F)
    (w : window 3 (fun i => cost (F i)) 0 ≤ 6*3+2) : False := by
  norm_num [window,Finset.sum_range_succ] at w
  have A0 := inside_bound (h.2 0).1
  have B0 := cost_bound (h.2 0).1
  have T0 := tax h 0
  have C0 := (outer_bound (h.2 0).2).2
  have A1 := inside_bound (h.2 1).1
  have B1 := cost_bound (h.2 1).1
  have T1 := tax h 1
  have C1 := (outer_bound (h.2 1).2).2
  have A2 := inside_bound (h.2 2).1
  have B2 := cost_bound (h.2 2).1
  have T2 := tax h 2
  have C2 := (outer_bound (h.2 2).2).2
  have D := h.1 (-1)
  have E := h.1 0
  norm_num at D E C0 C1 C2 T0 T1 T2
  rw [E,show (turn (F 0)).x=rot (F 0).x from rfl,rot_total] at C2
  have G := congrArg cost D
  rw [turn_cost] at G
  rw [←G] at T0
  unfold cost at *
  omega

theorem lower {k w : ℕ} (m : k%6=3) (a : Attains k w) : 6*k+3 ≤ w := by
  by_contra d
  obtain ⟨F,h,rfl⟩ := columns.mp a
  by_cases p : k=3
  · subst k
    exact smallCase h (by omega)
  exact large h (by omega) m (by omega)

end Singleton
