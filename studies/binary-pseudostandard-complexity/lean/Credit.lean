import Mass
namespace SixN

variable {u : Stream} {m p n : Nat} {e t : Bool} {H : Bool → Nat}

theorem Next.trim (a : Next u m p) (mn : m<n) (np : n≤p) (t f : Bool) :
    slot u n t f=slot u p t f := by
  have q := limit u n t f
  have z := limit u p t f
  have x := (spec u n t f).le (m:=p) (by omega)
  suffices y : slot u p t f≤n+1 from Nat.le_antisymm x ((spec u p t f).le y)
  rcases spec u p t f with y|⟨y,_⟩|⟨i,y,r,_⟩
  · omega
  · omega
  by_contra fail
  exact a.2.2.2 i (by omega) (by omega) ⟨t,r⟩

theorem Credit.loop (z : Credit u m H) (a : Next u m p) (b : Mirror u m e)
    (hm : 0<m) (c : Closes u m p e) : Credit u p H := by
  have w := overlap b c
  have v := z.2.1 e (u m ^^ e)
  refine ⟨fun f => loop_match a b hm c (z.1 f) ?_,?_,?_⟩
  · by_cases y : f=(u m ^^ e)
    · subst f;left; omega
    exact Or.inr y
  · intro t f
    have j := z.2.1 t f
    by_cases d : t≠e ∨ f≠(u m ^^ e)
    · rw [a.keep b hm d]
      have := a.1; omega
    have r : t=e := by by_contra h; exact d (Or.inl h)
    have x : f=(u m ^^ e) := by by_contra h; exact d (Or.inr h)
    subst t f
    rw [a.replace b]
    omega
  · have := a.mass_change b hm
    have := z.2.2
    omega

def rebate (f : Bool) (k : Nat) (y : Bool) := if y=f then k else 1

theorem both_rebate (f : Bool) (k : Nat) : both (rebate f k)=k+1 := by
  rw [both_eq _ f]; simp [rebate]

theorem Next.switch (a : Next u m p) (b : Mirror u m e)
    (hm : 0<m) (c : Closes u m p t) (d : t≠e) (mn : m≤n) (np : n≤p) :
    let H := rebate (u m ^^ e) (n-m)
    (∀ f, Match u p f (H f)) ∧ (∀ x f, slot u p x f+H f≤n+2) ∧
    n+6≤both (mass u p)+both H := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro f
    unfold rebate
    split
    · rename_i k; subst f; exact switch_match a b hm c d (by omega)
    exact match_one _ _ _
  · intro x f
    unfold rebate
    split
    · rename_i k; subst f
      by_cases w : x=e
      · subst x; rw [a.replace b]; omega
      rw [a.keep b hm (Or.inl w)]
      have := limit u m x (u m ^^ e)
      omega
    rename_i k
    rw [a.keep b hm (Or.inr k)]
    have := limit u m x f
    omega
  · rw [both_rebate]
    have := a.switched_mass b hm d
    omega

theorem credit (g : Generalized u) (y : Pal u p) (hp : 0<p) :
    ∃ H, Credit u p H := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases d : p=1
    · subst p; exact ⟨_,initial u⟩
    obtain ⟨m,hm,a⟩ := next_before y (by omega)
    obtain ⟨e,b⟩ := a.2.1
    obtain ⟨t,v⟩ := y
    have c := g.normal a v
    by_cases z : t=e
    · subst t
      obtain ⟨H,h⟩ := ih m a.1 a.2.1 hm
      exact ⟨H,h.loop a b hm c⟩
    exact ⟨_,a.switch b hm c z (Nat.le_of_lt a.1) (Nat.le_refl _)⟩

end SixN
