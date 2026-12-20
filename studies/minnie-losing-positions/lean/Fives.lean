import Fours

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {a b c m r : ℕ} {X Y H J : Pos}

def steps (a : ℕ) := a/4 - (if a%4=1 then 1 else 2)
def depth (X : Pos) := (X.map steps).sum
def Regular (X : Pos) := ∀ a∈X, a=5 ∨ 8≤a
def Quint (X : Pos) :=
  X.sum%2=0 ∧ ¬TypeTwo X ∧ 5∈X ∧ Regular X ∧ depth X %2=0
def EarlierFive (n : ℕ) := ∀ X : Pos, X.sum<n → AtLeast 5 X → (P (5 ::ₘ X) ↔ Quint X)

@[simp] theorem depth_cons (a : ℕ) (X : Pos) :
    depth (a ::ₘ X) = steps a + depth X := by simp [depth]
@[simp] theorem regular_cons : Regular (a ::ₘ X) ↔ (a=5 ∨ 8≤a) ∧ Regular X := by
  simp [Regular]
theorem Regular.bound (h : Regular X) : AtLeast 5 X := by
  intro a ha
  have := h a ha
  omega
theorem steps_next (e : b=5 ∨ 8≤b) : steps (b+4) = steps b + 1 := by
  unfold steps
  split_ifs <;> omega

theorem next_four (b : ℕ) (X : Pos) : TypeTwo ((b+4) ::ₘ X) ↔ TypeTwo (b ::ₘ X) := by
  by_cases h : allEven X <;> by_cases k : b%2=0 <;>
    simp only [TypeTwo,halves_cons,even_cons,show (b+4)%2=b%2 by omega,h,k,and_false,
      true_and,false_and,iff_true,iff_false] <;> omega

theorem next_two (h : 0<b) (X : Pos) : TypeTwo ((b+2) ::ₘ X) ↔ ¬TypeTwo (b ::ₘ X) := by
  rw [toggle,put_pos h]

theorem some_step (d : depth X %2 ≠ 0) : ∃ a∈X, a=9 ∨ 12≤a := by
  by_contra! f
  have e : depth X=0 := by
    clear d
    induction X using Multiset.induction_on with
    | empty => rfl
    | cons a X ih =>
      have u := ih (fun b hb => f b (mem_cons_of_mem hb))
      have z := f a (mem_cons_self _ _)
      rw [depth_cons,u]
      unfold steps
      split <;> omega
  exact d (by simp [e])

theorem has_six (h : AtLeast 5 (6 ::ₘ Y)) (p : P (5 ::ₘ 6 ::ₘ Y))
    (e : (6 ::ₘ Y).sum%2=0) (z : ¬ TypeTwo (6 ::ₘ Y)) : False := by
  have f := (floor_cons.mp h).2
  have t : TypeTwo Y := by
    by_contra d
    apply z
    rw [next_four 2,toggle_two]
    exact d
  rw [sum_cons] at e
  have q : N (5 ::ₘ Y) := win_by
    (Move.keep (by decide : 0<2) (by decide) (f.mono (by decide)))
    ((two_iff (f.mono (by decide))).mpr ⟨by omega,no_small f (by decide),t⟩)
  rw [cons_swap] at p
  exact p (win_by (Move.keep (by decide : 0<1) (by decide) (floor_cons.mpr ⟨by decide,f⟩))
    ((classify _).oneLose rfl (by rw [sum_cons]; omega) q))

theorem has_seven (h : AtLeast 5 (7 ::ₘ Y)) (p : P (5 ::ₘ 7 ::ₘ Y))
    (e : (7 ::ₘ Y).sum%2=0) (z : ¬ TypeTwo (7 ::ₘ Y)) : False := by
  have f := (floor_cons.mp h).2
  have t : TypeTwo (5 ::ₘ Y) := by
    by_contra d
    exact z ((next_two (by decide : 0<5) Y).mpr d)
  rw [sum_cons] at e
  rw [cons_swap] at p
  have a : AtLeast 5 (5 ::ₘ Y) := floor_cons.mpr ⟨le_rfl,f⟩
  exact p (win_by (Move.keep (by decide : 0<2) (by decide) a)
    ((two_iff (a.mono (by decide))).mpr ⟨by rw [sum_cons]; omega,no_small a (by decide),t⟩))

theorem five_necessary (ih : EarlierFive n) (s : X.sum=n)
    (l : AtLeast 5 X) (p : P (5 ::ₘ X)) : Quint X := by
  have e : X.sum%2=0 := by
    by_contra d
    exact p (odd_tail (by decide) l (by omega))
  have t : ¬TypeTwo X := fun k => p (win_by
    (Move.keep (by decide : 0<2) (by decide) (l.mono (by decide)))
    ((two_iff (l.mono (by decide))).mpr ⟨e,no_small l (by decide),k⟩))
  have f : 5∈X := by
    by_contra z
    apply p
    apply large_win (by decide) l
    intro a ha
    have := l a ha
    have d : a≠5 := fun h => z (h ▸ ha)
    omega
  have g : Regular X := by
    intro a ha
    have := l a ha
    obtain ⟨Y,rfl⟩ := exists_cons_of_mem ha
    rcases (show a=5 ∨ a=6 ∨ a=7 ∨ 8≤a by omega) with rfl|rfl|rfl|b
    · exact .inl rfl
    · exact False.elim (has_six l p e t)
    · exact False.elim (has_seven l p e t)
    exact .inr b
  refine ⟨e,t,f,g,?_⟩
  by_contra d
  obtain ⟨a,ha,hb⟩ := some_step d
  obtain ⟨Y,rfl⟩ := exists_cons_of_mem ha
  obtain ⟨b,rfl⟩ : ∃ b, a=b+4 := ⟨a-4,by omega⟩
  have z : b=5 ∨ 8≤b := by omega
  have v := (regular_cons.mp g).2
  have w : Regular (b ::ₘ Y) := regular_cons.mpr ⟨z,v⟩
  have m := (mem_cons.mp f).resolve_left (by omega)
  rw [sum_cons] at s e
  rw [depth_cons,steps_next z] at d
  rw [next_four] at t
  rw [cons_swap] at p
  refine p (win_by (Move.keep (show 0<b by omega) (by omega)
    (floor_cons.mpr ⟨by omega,v.bound.mono (by omega)⟩)) ?_)
  rw [cons_swap]
  apply (ih _ (by rw [sum_cons]; omega) w.bound).mpr
  exact ⟨by rw [sum_cons]; omega,t,mem_cons_of_mem m,w,by rw [depth_cons]; omega⟩

theorem Quint.tailN (g : Quint X) : N X := by
  obtain ⟨e,_,h,r,_⟩ := g
  obtain ⟨Y,rfl⟩ := exists_cons_of_mem h
  rw [sum_cons] at e
  exact odd_tail (by decide) (floor_cons.mp r.bound).2 (by omega)

theorem five_self (g : Quint X) (hb : b<5) : N (put b X) := by
  have l := g.2.2.2.1.bound
  obtain ⟨e,t,f,_,_⟩ := (show Quint X from g)
  rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact g.tailN
  · exact (classify _).oneWin rfl (l.mono (by decide)) e
  · exact (classify _).twoWin rfl (l.mono (by decide)) e (.inr t)
  · rw [put_pos (by decide)]
    by_contra p
    have h := (three_iff (l.mono (by decide))).mp p
    exact h.2.elim (fun a => t a.2) (fun a => a.2.1 f)
  rw [put_pos (by decide)]
  by_contra p
  have h := ((four_iff (l.mono (by decide))).mp p).1 5 f
  omega

theorem five_cut (ih : EarlierFive n) (s : (a ::ₘ Y).sum=n) (h : Quint (a ::ₘ Y))
    (hb : b<a) (d : a-b≤5) : N (5 ::ₘ put b Y) := by
  by_cases e : a=5
  · subst a
    rw [← put_swap]
    exact five_self h hb
  obtain ⟨o,t,f,r,z⟩ := h
  have a8 := (regular_cons.mp r).1.resolve_left e
  have l := (regular_cons.mp r).2.bound
  rw [sum_cons] at s o
  rw [put_pos (by omega)]
  by_cases b3 : b=3
  · subst b
    rw [cons_swap]
    exact odd_tail (by decide) (floor_cons.mpr ⟨by decide,l.mono (by decide)⟩)
      (by rw [sum_cons]; omega)
  by_cases b4 : b=4
  · subst b
    rw [cons_swap]
    by_contra p
    have q := ((four_iff (floor_cons.mpr ⟨by decide,l.mono (by decide)⟩)).mp p).1
    exact (by decide : 5≠4) (q 5 (mem_cons_self _ _))
  have m : AtLeast 5 (b ::ₘ Y) := floor_cons.mpr ⟨by omega,l⟩
  by_contra p
  have g := (ih _ (by rw [sum_cons]; omega) m).mp p
  obtain ⟨eo,tt,_,rr,zz⟩ := g
  rw [sum_cons] at eo
  rcases (show a=b+2 ∨ a=b+4 by omega) with rfl|rfl
  · exact t ((next_two (by omega) Y).mpr tt)
  rw [depth_cons,steps_next (regular_cons.mp rr).1] at z
  rw [depth_cons] at zz
  omega

theorem five_iff (l : AtLeast 5 X) : P (5 ::ₘ X) ↔ Quint X := by
  have a : ∀ n, EarlierFive n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hy g
      have f := ih Y.sum hy
      refine ⟨five_necessary f rfl g,?_⟩
      intro h
      apply lose_iff.mpr
      intro J j
      rcases move_cases j with ⟨b,d,rfl⟩ | ⟨a,b,Z,rfl,d,u,rfl⟩
      · exact five_self h d
      exact five_cut f rfl h d u
  exact a (X.sum+1) X (by omega) l

end
end Minnie
