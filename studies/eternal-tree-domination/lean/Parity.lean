import Equality

namespace Guards

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {k n : ℕ}

theorem parity (h : G.IsTree) (r x y : V) :
    G.dist x y % 2 = (G.dist r x + G.dist r y) % 2 := by
  by_cases e : x=y
  · subst y
    rw [dist_self]
    omega
  obtain ⟨z,a,d⟩ := step h.connected e
  have f := h.dist_eq_dist_add_one_of_adj r a
  have i := parity h r z y
  omega
termination_by G.dist x y
decreasing_by omega

theorem inject {p : Post V n} (d : Partition G k p)
    {m : ℕ} {q : Post V m} (s : Separated G (k/2) q) :
    ∃ f : Fin m → Fin n, ∀ i j, i ≠ j → f i=f j →
      G.dist (q i) (q j)=k ∧ k%2=1 := by
  choose f a using fun i => d.1 (q i)
  refine ⟨f,fun i j ne e => ?_⟩
  have b := d.2 (f i) _ _ (a i) (show G.dist (p (f i)) (q j) ≤ k by rw [e]; exact a j)
  have c := s _ _ ne
  omega

variable [Fintype V]

theorem even (h : G.IsTree) (r : k%2=0) :
    gamma G k=online G k ↔ gamma G k=gamma G (k/2) := by
  have u := half_upper h.connected k
  have v := gamma_le_online G k
  refine ⟨?_,fun d => by omega⟩
  intro e
  obtain ⟨p,s⟩ := maximum h k
  obtain ⟨q,t⟩ := maximum h (k/2)
  obtain ⟨f,a⟩ := inject ((classification h s).mp e) t
  have b : Function.Injective f := by
    intro i j d
    by_contra ne
    have := (a i j ne d).2
    omega
  have l : gamma G (k/2) ≤ gamma G k := by simpa using Fintype.card_le_of_injective f b
  omega

theorem doubled (h : G.IsTree) (e : gamma G k=online G k) :
    gamma G (k/2) ≤ 2*gamma G k := by
  obtain ⟨p,s⟩ := maximum h k
  obtain ⟨q,t⟩ := maximum h (k/2)
  obtain ⟨f,a⟩ := inject ((classification h s).mp e) t
  obtain ⟨r⟩ := h.connected.nonempty
  let g (i) : Fin 2 × Fin (gamma G k) := (⟨G.dist r (q i)%2,by omega⟩,f i)
  have b : Function.Injective g := by
    intro i j d
    have z : G.dist r (q i)%2=G.dist r (q j)%2 := congrArg (fun x => x.1.val) d
    by_contra ne
    obtain ⟨w,l⟩ := a i j ne (congrArg Prod.snd d)
    have := parity h r (q i) (q j)
    omega
  simpa using Fintype.card_le_of_injective g b

end Guards
