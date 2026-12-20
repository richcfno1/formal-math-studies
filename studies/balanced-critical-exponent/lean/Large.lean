import Start

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

theorem setup {g : Palette} {q : ℕ} (sh : Shape g q) (hn : 40 ≤ g.n) :
    Sound g ∧ Wide g ((root q).step true) ∧ Wide g ((root q).step false) := by
  have big : 2*g.n+1 ≤ g.D ∧ g.D ≤ 2*g.n+2 := by
    unfold Palette.D Palette.d
    rcases sh with h|h <;> omega
  have snd : Sound g := by
    constructor
    · unfold Palette.M
      have p := Nat.mul_le_mul_right (2*g.n*(g.n+1)) g.ha
      nlinarith
    · omega
  have w (b : Bool) : Wide g ((root q).step b) := by
    have low (u v : ℕ) (lat : ((root q).step b).lattice g u v) (uv : 0 < u+v) :
        40*g.D ≤ (u+v)^2 := by
      rw [up] at lat
      have B := lat.2
      let r := if b then u else v
      change g.M ∣ (u+v)*(q-1)+r*1 at B
      have bound : g.n ≤ q ∧ q ≤ g.n+2 := by rcases sh with h|h <;> omega
      have rq : r ≤ u+v := by unfold r; split <;> omega
      have pos : 0 < (u+v)*(q-1)+r*1 :=
        Nat.add_pos_left (Nat.mul_pos uv (by omega)) _
      have ub := Nat.le_of_dvd pos B
      unfold Palette.M at ub
      have z : 2*g.n ≤ u+v+2 := by
        by_contra! e
        have t := Nat.mul_le_mul_right (g.n+2) (show u+v+3 ≤ 2*g.n by omega)
        have l := Nat.mul_le_mul_left (u+v) (show q-1 ≤ g.n+1 by omega)
        linarith
      nlinarith
    refine ⟨fun u v lat hu _ => low u v lat (by omega),?_⟩
    intro u v lat uv
    exact (low u v lat uv).trans (Nat.pow_le_pow_left (by omega) _)
  exact ⟨snd,w _,w _⟩

theorem side_odd {g : Palette} {q : ℕ} (a : g.a = 2) (b : q = g.n+2)
    (hn : 40 ≤ g.n) : Side g ((root q).step true) := by
  intro u v lat hv vu
  rw [up] at lat
  obtain ⟨x,y⟩ := lat
  simp only [root,Nat.mul_one,Nat.mul_zero,Nat.add_zero,↓reduceIte,b,a] at x y
  rw [show g.n+2-1=g.n+1 by omega] at y
  have hit : 2*(g.n+1) ∣ u := by
    have first := Nat.mul_dvd_mul_right x (g.n+1)
    have m : 2*(g.n+1) ∣ g.M := ⟨g.n,by unfold Palette.M; ring⟩
    exact (Nat.dvd_add_right first).mp (dvd_trans m y)
  have e := Nat.le_of_dvd (show 0 < u by omega) hit
  have D : g.D = 2*g.n+1 := by unfold Palette.D Palette.d; omega
  nlinarith

theorem unfold_upper {g : Palette} {q : ℕ} (sh : Shape g q) (hn : 40 ≤ g.n)
    {b : Bool} (snd : Sound g) (r : Ready g ((root q).step b))
    (odd : g.a = 2 → b = true) : Upper g.d := by
  let w : Sound.State g := ⟨_,r⟩
  obtain ⟨u,h⟩ := snd.exists_limit w
  have c := snd.range h
  obtain ⟨p,k,x,y⟩ := ratio_of_turn c.low c.high
  have z : Tuned g q (branch b u) ∧ (root q).safe g (branch b u) := by
    rcases sh with ⟨a,e⟩|⟨a,e⟩
    · rw [odd a]
      exact root_odd a e hn p k
    apply root_even a e hn
    · cases b <;> linarith
    · cases b
      · linarith
      change 4*(1/(1+u)) ≤ 3.5
      have pos : 0 < 1+u := by linarith [c.low]
      field_simp
      linarith [c.low]
    · cases b <;> tauto
  exact construct z.1 (prepend z.2 (snd.chain h))

theorem large_upper {g : Palette} {q : ℕ} (sh : Shape g q) (hn : 40 ≤ g.n) :
    Upper g.d := by
  obtain ⟨s,l,r⟩ := setup sh hn
  have qp : 0 < q := by rcases sh with h|h <;> omega
  have right : (root q).R.len = 1 := rfl
  by_cases ok : Side g ((root q).step true)
  · apply unfold_upper sh hn (b:=true) s _ (by simp)
    refine ⟨step_regular root_regular _,l,ok,?_,?_,?_⟩
    all_goals simp only [step,↓reduceIte,Ray.len_plus,root_len qp]; omega
  have th := swapping ok
  apply unfold_upper sh hn (b:=false) s _ _
  swap
  · intro a
    have b : q = g.n+2 := by rcases sh with h|h <;> omega
    exact (ok (side_odd a b hn)).elim
  refine ⟨step_regular root_regular _,r,forced (step_regular root_regular _) s.bound th,?_,?_,
    fun _ => th⟩
  all_goals simp only [step,Bool.false_eq_true,↓reduceIte,Ray.len_plus,root_len qp]; omega
end Node

end
end Balance
