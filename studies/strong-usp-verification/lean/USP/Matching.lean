import USP.Defs

/-!
# Perfect matchings of the cyclic support

The off-diagonal part consists of the instance edges, a fixed matching
P, and a shifted matching Q.  Using even one off-diagonal edge forces
all of P and Q by traversing the cycle.
-/

namespace SUSP
open Family

variable {I : Type} {s : Equiv.Perm I} {E : Edges I}

private def lifted (s : Equiv.Perm I) (M : Edges I) (a b c : Row I) : Prop :=
  (∃ i j k, a=(X,i) ∧ b=(Y,j) ∧ c=(Z,k) ∧ M i j k) ∨
  (∃ i, a=(Y,i) ∧ b=(Z,i) ∧ c=(X,i)) ∨
  (∃ i, a=(Z,i) ∧ b=(X,i) ∧ c=(Y,s i))

theorem liftPerfect (s : Equiv.Perm I) {M : Edges I} (h : Perfect E M) :
    Perfect (target s E) (lifted s M) := by
  constructor
  · intro x y z hz
    rcases hz with ⟨i,j,k,rfl,rfl,rfl,hm⟩ | hpq
    · exact .inr (.inl ⟨i,j,k,rfl,rfl,rfl,h.sub hm⟩)
    · exact .inr (.inr hpq)
  · rintro ⟨c,i⟩
    cases c with
    | X =>
      obtain ⟨j,k,hm⟩ := h.coverX i
      exact ⟨(Y,j),(Z,k),.inl ⟨i,j,k,rfl,rfl,rfl,hm⟩⟩
    | Y => exact ⟨(Z,i),(X,i),.inr (.inl ⟨i,rfl,rfl,rfl⟩)⟩
    | Z => exact ⟨(X,i),(Y,s i),.inr (.inr ⟨i,rfl,rfl,rfl⟩)⟩
  · rintro ⟨c,j⟩
    cases c with
    | X => exact ⟨(Z,j),(Y,s j),.inr (.inr ⟨j,rfl,rfl,rfl⟩)⟩
    | Y =>
      obtain ⟨i,k,hm⟩ := h.coverY j
      exact ⟨(X,i),(Z,k),.inl ⟨i,j,k,rfl,rfl,rfl,hm⟩⟩
    | Z => exact ⟨(Y,j),(X,j),.inr (.inl ⟨j,rfl,rfl,rfl⟩)⟩
  · rintro ⟨c,k⟩
    cases c with
    | X => exact ⟨(Y,k),(Z,k),.inr (.inl ⟨k,rfl,rfl,rfl⟩)⟩
    | Y => exact ⟨(Z,s.symm k),(X,s.symm k),.inr (.inr
        ⟨s.symm k,rfl,rfl,by simp⟩)⟩
    | Z =>
      obtain ⟨i,j,hm⟩ := h.coverZ k
      exact ⟨(X,i),(Y,j),.inl ⟨i,j,k,rfl,rfl,rfl,hm⟩⟩
  · intro x y z y' z' h1 h2
    rcases h1 with ⟨i,j,k,rfl,rfl,rfl,hm⟩ | ⟨i,rfl,rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩ <;>
      rcases h2 with ⟨i',j',k',hx,rfl,rfl,hm'⟩ | ⟨i',hx,rfl,rfl⟩ | ⟨i',hx,rfl,rfl⟩ <;>
      cases hx
    · obtain ⟨rfl,rfl⟩ := h.uniqX hm hm'
      exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · intro x y z x' z' h1 h2
    rcases h1 with ⟨i,j,k,rfl,rfl,rfl,hm⟩ | ⟨i,rfl,rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩ <;>
      rcases h2 with ⟨i',j',k',rfl,hy,rfl,hm'⟩ | ⟨i',rfl,hy,rfl⟩ | ⟨i',rfl,hy,rfl⟩ <;>
      cases hy
    · obtain ⟨rfl,rfl⟩ := h.uniqY hm hm'
      exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · intro x y z x' y' h1 h2
    rcases h1 with ⟨i,j,k,rfl,rfl,rfl,hm⟩ | ⟨i,rfl,rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩ <;>
      rcases h2 with ⟨i',j',k',rfl,rfl,hz,hm'⟩ | ⟨i',rfl,rfl,hz⟩ | ⟨i',rfl,rfl,hz⟩ <;>
      simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq] at hz <;>
      obtain ⟨hfst,rfl⟩ := hz <;> cases hfst
    · obtain ⟨rfl,rfl⟩ := h.uniqZ hm hm'
      exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

section Readback

variable {M : Edges (Row I)} (h : Perfect (target s E) M)
include h

theorem p_of_d {i j k : I} (hd : M (X,i) (Y,j) (Z,k)) :
    M (Y,i) (Z,i) (X,i) := by
  obtain ⟨x,y,hm⟩ := h.coverZ (X,i)
  rcases h.sub hm with ⟨rfl,rfl⟩ | ⟨u,v,w,_,_,hz,_⟩ | ⟨u,rfl,rfl,hz⟩ | ⟨u,_,_,hz⟩
  · cases (h.uniqX hd hm).1
  · cases hz
  · cases hz
    exact hm
  · cases hz

theorem q_of_p {i : I} (hp : M (Y,i) (Z,i) (X,i)) :
    M (Z,i) (X,i) (Y,s i) := by
  obtain ⟨x,z,hm⟩ := h.coverY (X,i)
  rcases h.sub hm with ⟨rfl,rfl⟩ | ⟨u,v,w,_,hy,_,_⟩ | ⟨u,_,hy,_⟩ | ⟨u,rfl,hy,rfl⟩
  · cases (h.uniqZ hp hm).1
  · cases hy
  · cases hy
  · cases hy
    exact hm

theorem p_of_q {i : I} (hq : M (Z,i) (X,i) (Y,s i)) :
    M (Y,s i) (Z,s i) (X,s i) := by
  obtain ⟨y,z,hm⟩ := h.coverX (Y,s i)
  rcases h.sub hm with ⟨rfl,rfl⟩ | ⟨u,v,w,hx,_,_,_⟩ | ⟨u,hx,rfl,rfl⟩ | ⟨u,hx,_,_⟩
  · cases (h.uniqZ hq hm).1
  · cases hx
  · cases hx
    exact hm
  · cases hx

theorem forceP (hs : ∀ i j, ∃ n : ℕ, s^[n] i = j)
    (halt : ∃ x y z, M x y z ∧ ¬ (x = y ∧ y = z)) :
    ∀ i, M (Y,i) (Z,i) (X,i) := by
  have hex : ∃ i, M (Y,i) (Z,i) (X,i) := by
    obtain ⟨x,y,z,hm,hne⟩ := halt
    rcases h.sub hm with hdiag | ⟨i,j,k,rfl,rfl,rfl,_⟩ | ⟨i,rfl,rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩
    · exact (hne hdiag).elim
    · exact ⟨i, p_of_d h hm⟩
    · exact ⟨i, hm⟩
    · exact ⟨s i, p_of_q h hm⟩
  obtain ⟨i,hi⟩ := hex
  intro j
  obtain ⟨n,rfl⟩ := hs i j
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact p_of_q h (q_of_p h ih)

theorem readback (hp : ∀ i, M (Y,i) (Z,i) (X,i)) :
    Perfect E (fun i j k => M (X,i) (Y,j) (Z,k)) := by
  constructor
  · intro i j k hm
    rcases h.sub hm with ⟨hx,_⟩ | ⟨u,v,w,hx,hy,hz,he⟩ | ⟨u,hx,_,_⟩ | ⟨u,hx,_,_⟩
    · cases hx
    · cases hx; cases hy; cases hz
      exact he
    · cases hx
    · cases hx
  · intro i
    obtain ⟨y,z,hm⟩ := h.coverX (X,i)
    rcases h.sub hm with ⟨rfl,rfl⟩ | ⟨u,v,w,_,rfl,rfl,_⟩ | ⟨u,hx,_,_⟩ | ⟨u,hx,_,_⟩
    · cases (h.uniqZ (hp i) hm).1
    · exact ⟨v,w,hm⟩
    · cases hx
    · cases hx
  · intro j
    obtain ⟨x,z,hm⟩ := h.coverY (Y,j)
    rcases h.sub hm with ⟨rfl,rfl⟩ | ⟨u,v,w,rfl,_,rfl,_⟩ | ⟨u,_,hy,_⟩ | ⟨u,_,hy,_⟩
    · cases (h.uniqX (hp j) hm).1
    · exact ⟨u,w,hm⟩
    · cases hy
    · cases hy
  · intro k
    obtain ⟨x,y,hm⟩ := h.coverZ (Z,k)
    rcases h.sub hm with ⟨rfl,rfl⟩ | ⟨u,v,w,rfl,rfl,_,_⟩ | ⟨u,_,_,hz⟩ | ⟨u,_,_,hz⟩
    · cases (h.uniqY (hp k) hm).1
    · exact ⟨u,v,hm⟩
    · cases hz
    · cases hz
  · intro i j k j' k' h1 h2
    exact ⟨congrArg Prod.snd (h.uniqX h1 h2).1, congrArg Prod.snd (h.uniqX h1 h2).2⟩
  · intro i j k i' k' h1 h2
    exact ⟨congrArg Prod.snd (h.uniqY h1 h2).1, congrArg Prod.snd (h.uniqY h1 h2).2⟩
  · intro i j k i' j' h1 h2
    exact ⟨congrArg Prod.snd (h.uniqZ h1 h2).1, congrArg Prod.snd (h.uniqZ h1 h2).2⟩

end Readback

/-- A nontrivial perfect matching exists precisely when the original 3DM
instance has a perfect matching. This step does not require linearity. -/
theorem target_iff {I : Type} [Nonempty I] (s : Equiv.Perm I)
    (hs : ∀ i j, ∃ n : ℕ, s^[n] i = j) (E : Edges I) :
    HasAlt (target s E) ↔ HasPM E := by
  constructor
  · rintro ⟨M,h,halt⟩
    exact ⟨_, readback h (forceP h hs halt)⟩
  · rintro ⟨M,h⟩
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨_, liftPerfect s h, (Y,i), (Z,i), (X,i),
      .inr (.inl ⟨i,rfl,rfl,rfl⟩), fun hdiag => by cases hdiag.1⟩

end SUSP
