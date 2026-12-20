import Belt

namespace ThirdTurn
open Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {c i j : ℕ} {w r t : Hue} {F G : ℕ → Hue → V}
variable {R : ℕ}

def Vacant (F : ℕ → Hue → V) (i R : ℕ) (s : Finset V) :=
  ∀ j, i < j → j < R → ∀ t, F j t ∈ s

theorem Vacant.after {a b : Bool} (L : Belt E c w F)
    (h : Vacant F i R s) (hr : R ≤ c) :
    Vacant F (i+2) R (next F i r a b s) := by
  intro j hj he t
  apply next_far (h j (by omega) he t)
  exact fun u lo hi _ => L.ne (by omega) (by omega) (Or.inl (by omega))

theorem march {i : ℕ} {s : Finset V} (L : Belt E c w F)
    (hi : i < R) (hr : R ≤ c) (he : i%2 = R%2)
    (h0 : F i r ∉ s) (h : Vacant F i R s) (hb : F R r ∉ s) :
    ¬ P E (F i r) s := by
  have hi' : i+2 ≤ c := by omega
  apply three L hi' h0 (h _ (by omega) (by omega))
  intro a b _ hy
  have hne : i+2 ≠ R := fun e => hb (e ▸ hy)
  exact march L (by omega) hr (by omega) (next_taken _ _ _ _ _ _)
    (h.after L hr) (fun v => hb (next_sub _ _ _ _ _ _ v))
termination_by R-i

theorem landing (L : Belt E c w F)
    (hi : i ≤ R) (hr : R ≤ c) (he : i%2 = R%2)
    (h : Vacant F i R s) (hb : F R r ∉ s) (hx : F i r ∈ s) :
    ¬ P E (F i r) (s.erase (F i r)) := by
  have hne : i ≠ R := fun e => hb (e ▸ hx)
  apply march L (R:=R) (by omega) hr he (notMem_erase _ _) _
    (fun v => hb (mem_erase.mp v).2)
  intro j hj he' t
  exact mem_erase.mpr ⟨L.ne (by omega) (by omega) (Or.inl (by omega)),h j hj he' t⟩

theorem protect {i : ℕ} {s : Finset V} (L : Belt E c 1 F) (lo : 2 ≤ i) (hi : i < c) (he : i%2 = (c-1)%2)
    (h0 : F i 0 ∉ s) (h2 : F i 2 ∉ s)
    (h : Vacant F i c s)
    (reserved : F 0 2 ∈ s) (guarded : F 1 0 ∉ s) :
    ¬ P E (F i 0) s := by
  by_cases e : i+1 = c
  · have h₁ := L.fwd i hi 0
    rw [e,L.seam,show (0:Hue)+1+1=2 by decide] at h₁
    -- At the seam the reverse edge comes from column i instead of column -1.
    apply jump h₁ reserved
    have tt := L.home i e 1
    rw [L.seam,show (1:Hue)+1=2 by decide,show (2:Hue)+1=0 by decide] at tt
    exact terminal tt (fun u => h2 (mem_erase.mp u).2) (fun u => guarded (mem_erase.mp u).2)
  have hi' : i+2 < c := by omega
  apply three L hi'.le h0 (h _ (by omega) (by omega))
  intro a b h₁ _
  have ha : a=true := by
    cases a
    · exact (h2 h₁).elim
    · rfl
  subst a
  have m : F (i+2) 2 ∉ next F i 0 true b s := by
    simp [next,cross,edge,show (1:Hue)+1=2 by decide]
  refine protect L (by omega) hi' (by omega) (next_taken _ _ _ _ _ _) m
    (h.after L (by omega)) ?_ ?_
  · apply next_far reserved
    exact fun u _ _ _ => L.ne (by omega) (by omega) (Or.inl (by omega))
  · exact fun u => guarded (next_sub _ _ _ _ _ _ u)
termination_by c-i

end
end ThirdTurn
