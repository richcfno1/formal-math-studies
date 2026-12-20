import Tokens

namespace Harmonic

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Rooted G}

theorem Rooted.first (R : Rooted G) (x : V) (n : x ≠ R.root) (q : 2 ≤ G.degree x) :
    ∃ y ∈ R.kids R.root, 2 ≤ G.degree y := by
  by_cases e : R.par x=R.root
  · exact ⟨x,R.kid.mpr ⟨n,e⟩,q⟩
  exact R.first (R.par x) e (R.parLarge n)
termination_by G.dist x R.root
decreasing_by have := (R.back x n).2; omega

def goal (n : ℕ) : ℚ := 10-24/(n:ℚ)

theorem cap (n : ℕ) : goal n ≤ 10 := sub_le_self _ (by positivity)

theorem monoGoal {m n : ℕ} (p : 0 < m) (h : m ≤ n) : goal m ≤ goal n := by
  unfold goal
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left
  · norm_num
  · positivity
  exact_mod_cast h

theorem offset {d : ℕ} (a : 2 ≤ d) : goal (d+4) ≤ goal (d+1)+4 := by
  unfold goal
  push_cast
  have z : ((d:ℚ)+1)*((d:ℚ)+4) ≥ 18 := by
    have g : (2:ℚ) ≤ d := by exact_mod_cast a
    nlinarith
  field_simp
  nlinarith

theorem needBank {d n : ℕ} (a : 2 ≤ d) (h : 3 ≤ n) (b : n ≤ 3*d) {z : ℚ}
    (p : 6 ≤ z) (q : 3 ≤ d → 8 ≤ z) (r : 5 ≤ d → 10 ≤ z) : goal n ≤ z := by
  by_cases l : 5 ≤ d
  · exact (cap _).trans (r l)
  by_cases m : 3 ≤ d
  · have w := monoGoal (by omega) (show n ≤ 12 by omega)
    exact w.trans (by norm_num [goal]; exact q m)
  have w := monoGoal (by omega) (show n ≤ 6 by omega)
  exact w.trans (by norm_num [goal]; exact p)

namespace Mark

variable (M : Mark R)

theorem reqTree (a : M.b R.root) (h : ∀ x, x ≠ R.root → G.degree x ≤ 2)
    (n : 3 ≤ Fintype.card V) : goal (Fintype.card V) ≤ M.bank+M.origin := by
  have u : goal (G.degree R.root+1) ≤ M.origin := by
    unfold goal; push_cast; exact M.rootRequest a
  have c := M.countBound h
  rw [M.volReq a] at c
  have p := R.size
  have b := M.flagsBound
  by_cases f : M.flags=0
  · have l := monoGoal (by omega) (show Fintype.card V ≤ G.degree R.root+1 by omega)
    exact l.trans (u.trans (le_add_of_nonneg_left M.safe))
  by_cases q : M.flags=1
  · have l := monoGoal (by omega) (show Fintype.card V ≤ G.degree R.root+4 by omega)
    rw [q] at b
    push_cast at b
    linarith [offset p]
  have j : (2:ℚ) ≤ M.flags := by exact_mod_cast (show 2 ≤ M.flags by omega)
  have t := monoGoal (show 0 < 3 by decide) (show 3 ≤ G.degree R.root+1 by omega)
  norm_num [goal] at t
  exact (cap _).trans (by linarith [M.rootRequest a])

theorem reqBranch (a : M.b R.root) (x : V) (w : x ≠ R.root) (d : 3 ≤ G.degree x) :
    goal (Fintype.card V) ≤ M.bank+M.origin := by
  obtain ⟨y,t,g⟩ := R.first x w (by omega)
  have l := (R.kid.mp t).1
  have b := M.noMark l ((M.request _).mp a _ t) g
  have c : 6 ≤ M.bank := by
    by_cases e : x=y
    · subst x
      exact (b.2 d).trans (M.save l)
    have z := (M.nonneg w).2 d
    linarith [b.1,M.pair w l e]
  have size := (show 3 ≤ G.degree R.root from d.trans (R.largest x))
  have z := monoGoal (show 0 < 4 by decide) (show 4 ≤ G.degree R.root+1 by omega)
  norm_num [goal] at z
  exact (cap _).trans (by linarith [M.rootRequest a])

theorem noReq (a : M.a R.root) (b : ¬ M.b R.root) (n : 3 ≤ Fintype.card V) :
    goal (Fintype.card V) ≤ M.bank+M.origin := by
  obtain ⟨u,v,w⟩ := M.rootSelected a b
  by_cases h : ∀ x, x ≠ R.root → G.degree x ≤ 2
  · by_cases l : M.flags=0
    · have g := M.countBound h
      have := M.volSelected a
      exact (needBank R.size n (by omega) u v w).trans (le_add_of_nonneg_left M.safe)
    have q : (1:ℚ) ≤ M.flags := by exact_mod_cast (show 1 ≤ M.flags by omega)
    exact (cap _).trans (by linarith [M.flagsBound])
  push Not at h
  obtain ⟨x,t,d⟩ := h
  have p := (M.nonneg t).2 d
  have g := v (d.trans_le (R.largest x))
  exact (cap _).trans (by linarith [M.save t])

theorem remaining (n : 3 ≤ Fintype.card V) : goal (Fintype.card V) ≤ M.bank+M.origin := by
  by_cases g : M.b R.root
  · by_cases h : ∀ x, x ≠ R.root → G.degree x ≤ 2
    · exact M.reqTree g h n
    push Not at h
    obtain ⟨x,t,d⟩ := h
    exact M.reqBranch g x t d
  by_cases a : M.a R.root
  · exact M.noReq a g n
  exact (cap _).trans ((M.rootNeither a g).trans (le_add_of_nonneg_left M.safe))

end Mark

theorem improved (h : G.IsTree) (n : 3 ≤ Fintype.card V) {t : ℕ} (p : Minimum G t) :
    7*(t:ℚ)+10-24/(Fintype.card V:ℚ) ≤ 12*index G := by
  obtain ⟨R⟩ := rootExists h n
  obtain ⟨M⟩ := markExists R
  have l := M.remaining n
  have k : (t:ℚ) ≤ (∑ x, M.cost x : ℕ)+(M.extra:ℚ) := by exact_mod_cast M.totalUpper p
  unfold goal at l
  linarith [M.account]

end Harmonic
