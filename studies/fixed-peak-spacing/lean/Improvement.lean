import Rates
namespace Peak
noncomputable section

def turan (D : List ℕ) : Prop := ∀ i ∈ D, ∀ j ∈ D, i ≤ j+1

variable {a d : ℕ} {D : List ℕ}

theorem bump (ha : 2 ≤ a) (m : a ∈ D) (lo : ∀ c ∈ D, a ≤ c) :
    ∃ E, profile E ∧ E.length=D.length ∧ E.sum=D.sum+1 ∧
      rate a * chain D 1 1 ≤ chain E 1 1 := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem m
  refine ⟨L++(a+1)::R,⟨by simp,?_⟩,by simp,by simp;omega,?_⟩
  · intro c hc
    simp only [List.mem_append,List.mem_cons] at hc
    rcases hc with h|rfl|h
    · exact ha.trans (lo _ (List.mem_append_left _ h))
    · omega
    · exact ha.trans (lo _ (by simp [h]))
  rw [span,span]
  exact rate_lower ha (fun c h => lo c (List.mem_append_left _ (List.mem_reverse.mp h)))
    (fun c h => lo c (by simp [h]))

theorem balance (ha : 2 ≤ a) (ad : a < d) (m : a ∈ D) (u : d+1 ∈ D)
    (b : ∀ c ∈ D, a ≤ c ∧ c ≤ d+1) :
    ∃ E, profile E ∧ E.length = D.length ∧ E.sum = D.sum ∧ chain D 1 1 < chain E 1 1 := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem u
  have hl (c) (h : c ∈ L) := b c (List.mem_append_left _ h)
  have hr (c) (h : c ∈ R) := b c (by simp [h])
  have ar : a ∈ L ∨ a ∈ R := by
    simpa [show a ≠ d+1 by omega] using m
  have ne : L.reverse ≠ [] ∨ R ≠ [] := by
    rcases ar with h|h
    · exact Or.inl (List.reverse_ne_nil_iff.mpr (List.ne_nil_of_mem h))
    · exact Or.inr (List.ne_nil_of_mem h)
  have lo : ∀ c ∈ L++d::R, a ≤ c := by
    intro c hc
    simp only [List.mem_append,List.mem_cons] at hc
    rcases hc with h|rfl|h
    · exact (hl _ h).1
    · exact ad.le
    · exact (hr _ h).1
  obtain ⟨E,p,l,s,r⟩ := bump ha (by simpa [show a≠d by omega] using ar) lo
  refine ⟨E,p,by simpa using l,by simp at s ⊢; omega,lt_of_lt_of_le ?_ r⟩
  have q := chain_pos (a:=L++d::R) (fun c h => ha.trans (lo c h)) zero_lt_one zero_lt_one
  rw [span] at q
  rw [span,span]
  exact rate_upper ha ad ne (fun c hc => hl c (List.mem_reverse.mp hc)) hr q

theorem improvement (p : profile D) (t : ¬turan D) :
    ∃ E, profile E ∧ E.length = D.length ∧ E.sum = D.sum ∧ chain D 1 1 < chain E 1 1 := by
  have ne : D.toFinset.Nonempty := by
    obtain ⟨c,h⟩ := List.exists_mem_of_ne_nil D p.1
    exact ⟨c,List.mem_toFinset.mpr h⟩
  let a := D.toFinset.min' ne
  let b := D.toFinset.max' ne
  have ma : a ∈ D := List.mem_toFinset.mp (D.toFinset.min'_mem ne)
  have mb : b ∈ D := List.mem_toFinset.mp (D.toFinset.max'_mem ne)
  have bound (c) (h : c ∈ D) : a ≤ c ∧ c ≤ b :=
    ⟨D.toFinset.min'_le c (List.mem_toFinset.mpr h),D.toFinset.le_max' c (List.mem_toFinset.mpr h)⟩
  have r : a+1 < b := by
    by_contra! l
    exact t (fun i hi j hj => (bound _ hi).2.trans
      (l.trans (Nat.add_le_add_right (bound _ hj).1 1)))
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  rw [e] at mb
  exact balance (p.2 _ ma) (by omega) ma mb (fun c h => by have := bound c h;omega)

end
end Peak
