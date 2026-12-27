import Universal

namespace RayMask

/-- An optional rational at each position. The first budget counts
erasures, the second arbitrary replacements. -/
def Fits (F : Grid) : List Probe → List (Option ℚ) → ℕ → ℕ → Prop
  | [],[],_,_ => True
  | _::L,none::r,e,f => 0 < e ∧ Fits F L r (e-1) f
  | P::L,some q::r,e,f =>
    if P F = q then Fits F L r e f else 0 < f ∧ Fits F L r e (f-1)
  | _,_,_,_ => False

def Confusable (L : List Probe) (F G : Grid) (e f g : ℕ) :=
  ∃ r, Fits F L r e f ∧ Fits G L r e g

variable {F G : Grid} {e f g : ℕ} {L : List Probe}

theorem thin (h : Confusable L F G e f g) :
    ∃ J : List Probe, J.Sublist L ∧ L.length ≤ J.length + e + f + g ∧ ∀ P ∈ J, P F = P G := by
  induction L generalizing e f g with
  | nil => exact ⟨[],List.Sublist.refl _,by simp,by simp⟩
  | cons P L ih =>
    obtain ⟨r,hr,ht⟩ := h
    cases r with
    | nil => simp [Fits] at hr
    | cons v r =>
      have skip (a b c : ℕ) (hl : a+b+c < e+f+g) (h₁ : Fits F L r a b)
          (h₂ : Fits G L r a c) :
          ∃ J : List Probe, J.Sublist (P::L) ∧ (P::L).length ≤ J.length + e + f + g ∧
            ∀ Q ∈ J, Q F = Q G := by
        obtain ⟨J,hj,hc,hs⟩ := ih (e := a) (f := b) (g := c) ⟨r,h₁,h₂⟩
        exact ⟨J,hj.cons P,by rw [List.length_cons]; omega,hs⟩
      cases v with
      | none =>
        rw [Fits] at hr ht
        exact skip (e-1) f g (by omega) hr.2 ht.2
      | some q =>
        rw [Fits] at hr ht
        split at hr <;> split at ht
        · obtain ⟨J,hj,hc,hs⟩ := ih (e := e) (f := f) (g := g) ⟨r,hr,ht⟩
          refine ⟨P::J,hj.cons_cons P,by simp only [List.length_cons]; omega,?_⟩
          intro Q hq
          rcases List.mem_cons.mp hq with rfl | h'
          · exact Eq.trans (by assumption : Q F = q) (Eq.symm (by assumption))
          · exact hs Q h'
        · exact skip e f (g-1) (by omega) hr ht.2
        · exact skip e (f-1) g (by omega) hr.2 ht
        · exact skip e (f-1) (g-1) (by omega) hr.2 ht.2

theorem suffix_collision (L : List Probe)
    (hs : ∀ P ∈ L.drop (e+f+g), P F = P G) :
    Confusable L F G e f g := by
  induction L generalizing e f g with
  | nil => exact ⟨[],trivial,trivial⟩
  | cons P L ih =>
    have tailEq (a b c : ℕ) (ht : e+f+g ≤ a+b+c+1) :
        ∀ Q ∈ L.drop (a+b+c), Q F = Q G := by
      intro Q hq
      apply hs
      have sub := List.drop_sublist_drop_left (l := P::L) ht
      exact sub.subset (by simpa using hq)
    by_cases he : 0 < e
    · obtain ⟨r,ha,hb⟩ := ih (e := e-1) (f := f) (g := g) (tailEq _ _ _ (by omega))
      exact ⟨none::r,⟨he,ha⟩,⟨he,hb⟩⟩
    by_cases hp : P F = P G
    · obtain ⟨r,ha,hb⟩ := ih (e := e) (f := f) (g := g) (tailEq _ _ _ (by omega))
      exact ⟨some (P G)::r,by simpa [Fits,hp] using ha,by simpa [Fits] using hb⟩
    by_cases hf : 0 < f
    · obtain ⟨r,ha,hb⟩ := ih (e := e) (f := f-1) (g := g) (tailEq _ _ _ (by omega))
      exact ⟨some (P G)::r,by simp [Fits,hp,hf,ha],by simp [Fits,hb]⟩
    have hg : 0 < g := by
      by_contra hz
      exact hp (hs P (by simp [show e+f+g = 0 by omega]))
    obtain ⟨r,ha,hb⟩ := ih (e := e) (f := f) (g := g-1) (tailEq _ _ _ (by omega))
    exact ⟨some (P F)::r,by simp [Fits,ha],by simp [Fits,Ne.symm hp,hg,hb]⟩

end RayMask
