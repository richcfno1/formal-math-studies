import Runs

namespace Singleton

def Tracks (F : ℤ → Col) (s : Bool) (t e i : ℤ) :=
  F i=tile s (t+i*e) ∧ F (i+1)=tile s (t+i*e+e)

variable {k : ℕ} {F : ℤ → Col} {s : Bool} {t e : ℤ}

set_option maxHeartbeats 1200000 in
theorem extend (h : Legal k F) (w : Small F) (b : Good F 0) (d : Direction e)
    (i : ℤ) (n : 0 < i) (g : Good F i)
    (ih : ∀ j, 0 ≤ j → j < i → Good F j → Tracks F s t e j) :
    Tracks F s t e i := by
  have prev (m : ℤ) (l : 1 ≤ m) (r : m ≤ i)
      (p : cost (F (i-m))=6) (q : cost (F (i-m+1))=6) :
      F (i-m+1)=tile s (t+i*e-(m-1)*e) ∧
      outside (tile s (t+i*e-(m-1)*e-e)).x
        (tile s (t+i*e-(m-1)*e)) (F (i-m+2)).x := by
    obtain ⟨A,B⟩ := ih (i-m) (by omega) (by omega) ⟨p,q⟩
    rw [show t+(i-m)*e+e=t+i*e-(m-1)*e by ring] at B
    have u := (h.2 (i-m+1)).2
    rw [add_sub_cancel_right,A,B,show i-m+1+1=i-m+2 by ring] at u
    exact ⟨B,by rw [show t+i*e-(m-1)*e-e=t+(i-m)*e by ring]; exact u⟩
  have z := w i
  have := cost_bound (h.2 (i-1)).1
  have := cost_bound (h.2 (i-2)).1
  have := cost_bound (h.2 (i-3)).1
  have := cost_bound (h.2 (i-4)).1
  have := cost_bound (h.2 (i-5)).1
  have limit (r : ℤ) (l : 0 ≤ r) (v : cost (F r) ≠ 6) : 2 ≤ r := by
    have a := b.1
    have f := b.2
    rw [zero_add] at f
    by_contra n
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> contradiction
  by_cases p : cost (F (i-1))=6
  · have u := prev 1 (by omega) (by omega) p (by rw [sub_add_cancel]; exact g.1)
    rw [sub_self,zero_mul,sub_zero,sub_add_cancel,show i-1+2=i+1 by omega] at u
    have a := extension d u.2
    have H := inside_bound (h.2 (i+1)).1
    have G := g.2
    unfold cost at G
    have b := fits_size a
    rw [sizeX] at b
    obtain ⟨f,r,C⟩ := perfect (h.2 (i+1)).1 (by omega) g.2
    have l : fits (tile f r).x (F (i+1)).x := by rw [C]; exact fun _ _ => rfl
    obtain ⟨rfl,a⟩ := strongStrong l a (by omega)
    exact ⟨u.1,C.trans (sameTile a.symm)⟩
  have ni := limit (i-1) (by omega) p
  obtain ⟨v,j,a,u,X,Y⟩ := pairReady h g
  have R := reverse_out (h.2 i).2
  rw [X,Y,show j+a=j- -a by ring] at R
  have U : Direction (-a) := by unfold Direction at *; omega
  have close (H : v=s ∧ j%6=(t+i*e)%6 ∧ -a= -e) : Tracks F s t e i := by
    rcases H with ⟨rfl,f,n⟩
    exact ⟨X.trans (sameTile f),Y.trans (sameTile (by omega))⟩
  have O := (h.2 (i-1)).2
  rw [sub_add_cancel,X,show i-1-1=i-2 by omega] at O
  by_cases q : cost (F (i-2))=6
  · by_cases r : cost (F (i-3))=6
    · have P := prev 3 (by omega) (by omega) r (by rwa [show i-3+1=i-2 by omega])
      rw [show i-3+1=i-2 by omega,show i-3+2=i-1 by omega,
          show (3:ℤ)-1=2 by omega] at P
      rw [P.1] at O
      have A : total (F (i-1)).x ≤ 5 := by
        have := inside_bound (h.2 (i-1)).1
        unfold cost at *
        omega
      have l := oneGap d U P.2 R A O
      rw [sub_add_cancel] at l
      exact close l
    have N := limit (i-3) (by omega) r
    have P := prev 5 (by omega) (by omega) (by omega) (by rw [show i-5+1=i-4 by omega]; omega)
    rw [show i-5+1=i-4 by omega,show i-5+2=i-3 by omega,
        show (5:ℤ)-1=4 by omega] at P
    have A := (h.2 (i-3)).2
    rw [show i-3-1=i-4 by omega,show i-3+1=i-2 by omega,P.1] at A
    have B := (h.2 (i-2)).2
    rw [show i-2-1=i-3 by omega,show i-2+1=i-1 by omega] at B
    have l := threeGap d U P.2 R (by omega) (by omega) q
      (h.2 _).1 (h.2 _).1 (h.2 _).1 A (reverse_out O) B
    rw [sub_add_cancel] at l
    exact close l
  have N := limit (i-2) (by omega) q
  have P := prev 4 (by omega) (by omega) (by omega) (by rw [show i-4+1=i-3 by omega]; omega)
  rw [show i-4+1=i-3 by omega,show i-4+2=i-2 by omega,
      show (4:ℤ)-1=3 by omega] at P
  have A := (h.2 (i-2)).2
  rw [show i-2-1=i-3 by omega,show i-2+1=i-1 by omega,P.1] at A
  have l := twoGap d U P.2 R (by omega) (by omega) (h.2 _).1 (h.2 _).1 A (reverse_out O)
  rw [sub_add_cancel] at l
  exact close l

theorem follow (h : Legal k F) (w : Small F) (b : Good F 0) (d : Direction e)
    (x : F 0=tile s t) (y : F 1=tile s (t+e)) (i : ℕ)
    (g : Good F i) : Tracks F s t e i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases n : i=0
    · subst i
      simp [Tracks,x,y]
    apply extend h w b d _ (by omega) g
    intro j l r a
    lift j to ℕ using l
    exact ih j (by omega) a

theorem noReturn (h : Legal k F) (w : Small F) (b : Good F 0) (m : k%6=3) : False := by
  obtain ⟨s,t,e,d,x,y⟩ := pairReady h b
  rw [zero_add] at y
  have g : Good F k := by
    unfold Good
    have v := h.1 0
    rw [zero_add] at v
    rw [v,add_comm (k:ℤ) 1,h.1,turn_cost,turn_cost]
    simpa [Good] using b
  have a := (follow h w b d x y k g).1
  have u := h.1 0
  rw [zero_add,x,turn_tile,a] at u
  have l : fits (tile s (t+1)).x (tile s (t+k*e)).x := by rw [u]; exact fun _ _ => rfl
  have p : fits (tile s (t+k*e)).x (tile s (t+k*e)).x := fun _ _ => rfl
  have r := (strongStrong l p (by rw [sizeX]; decide)).2
  rcases d with rfl|rfl
  · rw [mul_one] at r
    omega
  rw [mul_neg,mul_one] at r
  omega

theorem large (h : Legal k F) (hk : 6 ≤ k) (m : k%6=3)
    (a : window k (fun i => cost (F i)) 0 ≤ 6*k+2) : False := by
  obtain ⟨i,b⟩ := findPair h hk a
  have z := small h (by omega) a
  have l : Small (fun r => F (i+r)) := by
    intro j
    simp only [←add_sub_assoc]
    exact z (i+j)
  apply noReturn (shift h i) l _ m
  simpa [Good] using b

end Singleton
