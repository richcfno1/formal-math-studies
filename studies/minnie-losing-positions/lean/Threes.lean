import Conjecture1

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {a b c m r : ℕ} {X Y H J : Pos}

def Triple (X : Pos) :=
  X.sum%2=0 ∧ ((3∈X ∧ TypeTwo X) ∨ (3∉X ∧ 5∉X ∧ ¬ Uniform 4 X ∧ ¬ TypeTwo X))

theorem strip_four : Triple (4 ::ₘ X) ↔ Triple X := by
  simp [Triple,same_four,Nat.add_mod]

theorem floor_34 (l : AtLeast 3 X) (h : ∀ a ∈ X, a<5) : halves X %2=X.sum%2 := by
  induction X using Multiset.induction_on with
  | empty => rfl
  | cons a X ih =>
    have f := floor_cons.mp l
    have p := h a (mem_cons_self _ _)
    have d := ih f.2 (fun i hi => h i (mem_cons_of_mem hi))
    rw [halves_cons,sum_cons]
    omega

theorem get_big (l : AtLeast 3 X) (h : 3∈X ∨ 5∈X) (e : X.sum%2=0)
    (d : ¬ TypeTwo X) : ∃ a∈X, 5≤a := by
  by_contra! g
  have z := floor_34 l g
  apply d
  constructor
  · intro a
    omega
  intro a
  rcases h with h|h
  · have := a 3 h
    omega
  have := g 5 h
  omega

def EarlierThree (n : ℕ) := ∀ X : Pos, X.sum<n → AtLeast 3 X → (P (3 ::ₘ X) ↔ Triple X)

theorem three_necessary (ih : EarlierThree n) (s : X.sum=n)
    (l : AtLeast 3 X) (p : P (3 ::ₘ X)) : Triple X := by
  have e : X.sum%2=0 := by
    by_contra d
    exact p (odd_tail (by decide) l (by omega))
  have u : ¬Uniform 4 X := fun f => p ((classify _).fours rfl f)
  refine ⟨e,?_⟩
  by_cases d : TypeTwo X
  · left
    refine ⟨?_,d⟩
    by_contra t
    exact p (win_by (Move.keep (by decide : 0<2) (by decide) (l.mono (by decide)))
      ((two_iff (l.mono (by decide))).mpr ⟨e,t,d⟩))
  right
  have z : ¬(3∈X ∨ 5∈X) := by
    intro f
    obtain ⟨a,ha,pa⟩ := get_big l f e d
    by_cases b : 3∈X
    · obtain ⟨Y,rfl⟩ := exists_cons_of_mem ha
      obtain ⟨m,rfl⟩ : ∃ m, a=m+2 := ⟨a-2,by omega⟩
      have g := (floor_cons.mp l).2
      have k : 3∈Y := (mem_cons.mp b).resolve_left (by omega)
      have a : 3≤m := by omega
      rw [sum_cons] at s e
      apply p
      apply win_by (Move.other (show m<m+2 by omega) (g.mono (by omega)) (by omega))
      rw [put_pos (by omega)]
      apply (ih _ (by rw [sum_cons]; omega) (floor_cons.mpr ⟨a,g⟩)).mpr
      refine ⟨by rw [sum_cons]; omega,.inl ⟨mem_cons_of_mem k,?_⟩⟩
      by_contra z
      exact d ((toggle m Y).mpr (by rw [put_pos (by omega)]; exact z))
    obtain ⟨Y,rfl⟩ := exists_cons_of_mem (f.resolve_left b)
    have g := (floor_cons.mp l).2
    rw [sum_cons] at s e
    apply p
    apply win_by (Move.other (by decide : 3<5) (g.mono (by decide)) (by decide))
    rw [put_pos (by decide)]
    apply (ih _ (by rw [sum_cons]; omega) (floor_cons.mpr ⟨by decide,g⟩)).mpr
    refine ⟨by rw [sum_cons]; omega,.inl ⟨mem_cons_self _ _,?_⟩⟩
    by_contra z
    exact d ((toggle 3 Y).mpr z)
  exact ⟨fun a => z (.inl a), fun a => z (.inr a),u,d⟩

theorem Triple.tailN (ih : EarlierThree n) (s : X.sum=n)
    (l : AtLeast 3 X) (h : Triple X) : N X := by
  by_cases a : 3∈X
  · obtain ⟨Y,rfl⟩ := exists_cons_of_mem a
    have e := h.1
    rw [sum_cons] at e
    exact odd_tail (by decide) (floor_cons.mp l).2 (by omega)
  have u := h.2.resolve_left (fun k => a k.1)
  have g : AtLeast 4 X := by
    intro i hi
    have := l i hi
    have b : i≠3 := fun f => a (f ▸ hi)
    omega
  by_cases d : 4∈X
  · obtain ⟨Y,rfl⟩ := exists_cons_of_mem d
    have b := (floor_cons.mp g).2
    rw [sum_cons] at s
    exact win_by (Move.keep (by decide : 0<3) (by decide) (b.mono (by decide)))
      ((ih _ (by omega) (b.mono (by decide))).mpr (strip_four.mp h))
  apply rest_win
  · intro i hi
    have := g i hi
    have b : i≠4 := fun f => d (f ▸ hi)
    have c : i≠5 := fun f => u.2.1 (f ▸ hi)
    omega
  intro f
  subst X
  exact u.2.2.1 (by simp [Uniform])

theorem three_self (ih : EarlierThree n) (s : X.sum=n)
    (l : AtLeast 3 X) (h : Triple X) (d : b<3) : N (put b X) := by
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl
  · exact h.tailN ih s l
  · exact (classify _).oneWin rfl (l.mono (by decide)) h.1
  exact (classify _).twoWin rfl (l.mono (by decide)) h.1
    (h.2.elim (fun a => .inl a.1) (fun a => .inr a.2.2.2))

theorem three_cut (ih : EarlierThree n) (s : (a ::ₘ Y).sum=n)
    (l : AtLeast 3 (a ::ₘ Y)) (h : Triple (a ::ₘ Y))
    (hb : b<a) (d : a-b≤3) : N (3 ::ₘ put b Y) := by
  rw [← put_swap]
  by_cases e : a=3
  · subst a
    exact three_self ih s l h hb
  rw [put_swap]
  have f := floor_cons.mp l
  have o := h.1
  rw [sum_cons] at s o
  rw [put_pos (by omega)]
  by_cases b1 : b=1
  · have ha : a=4 := by omega
    subst a b
    rw [cons_swap]
    exact win_by (Move.erase (by decide : 0<1) (floor_cons.mpr
      ⟨by decide,f.2.mono (by decide)⟩)) ((ih _ (by omega) f.2).mpr (strip_four.mp h))
  by_cases b2 : b=2
  · subst b
    rw [cons_swap]
    by_contra q
    exact ((two_iff (floor_cons.mpr ⟨by decide,f.2.mono (by decide)⟩)).mp q).2.1
      (mem_cons_self _ _)
  have z : AtLeast 3 (b ::ₘ Y) := floor_cons.mpr ⟨by omega,f.2⟩
  by_cases le : a=b+2
  · subst a
    by_contra p
    have q := (ih _ (by rw [sum_cons]; omega) z).mp p
    have g := toggle b Y
    rw [put_pos (by omega)] at g
    rcases h.2 with ⟨u,t⟩|⟨u,j,_,t⟩
    · have k := (mem_cons.mp u).resolve_left (by omega)
      exact (g.mp t) (q.2.resolve_right (fun r => r.1 (mem_cons_of_mem k))).2
    have k : 3∉b ::ₘ Y := by
      intro v
      rcases mem_cons.mp v with p|p
      · exact j (mem_cons.mpr (.inl (by omega)))
      exact u (mem_cons_of_mem p)
    exact t (g.mpr (q.2.resolve_left (fun r => k r.1)).2.2.2)
  exact odd_tail (by decide) z (by rw [sum_cons]; omega)

theorem three_iff (l : AtLeast 3 X) : P (3 ::ₘ X) ↔ Triple X := by
  have a : ∀ n, EarlierThree n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hy g
      have f := ih Y.sum hy
      refine ⟨three_necessary f rfl g,?_⟩
      intro h
      apply lose_iff.mpr
      intro J j
      rcases move_cases j with ⟨b,d,rfl⟩ | ⟨a,b,Z,rfl,d,u,rfl⟩
      · exact three_self f rfl g h d
      exact three_cut f rfl g h d u
  exact a (X.sum+1) X (by omega) l

end
end Minnie
