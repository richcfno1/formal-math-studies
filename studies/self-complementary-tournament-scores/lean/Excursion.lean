import Counts
namespace Score
noncomputable section

/- A step is marked by the number of steps strictly before it. -/
structure Exc (w : W) : Prop where
  bal : Bal w
  nonempty : w ≠ []
  irreducible : ∀ a b, w = a++b → Bal a → a ≠ [] → b = []

theorem Exc.swap {w : W} (h : Exc w) : Exc (flip w) := by
  refine ⟨by simpa [Bal] using h.bal,by simpa [flip] using h.nonempty,?_⟩
  intro a b e ha he
  have u := congrArg flip e
  rw [flip_twice,flip_add] at u
  have v := h.irreducible _ _ u (by simpa [Bal] using ha) (by simpa [flip] using he)
  simpa [flip] using v

theorem Exc.short {w a b : W} (p : Exc w) (e : w = a++b) (ha : Bal a)
    (h : a.length < w.length) : a = [] := by
  by_contra q
  have z := p.irreducible a b e ha q
  simp [e,z] at h

theorem Exc.unique {e e' y y' : W} (p : Exc e) (q : Exc e') (h : e++y = e'++y') :
    e = e' ∧ y = y' := by
  rcases List.append_eq_append_iff.mp h with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩
  · simp [q.irreducible e a rfl p.bal p.nonempty]
  · simp [p.irreducible e' a rfl q.bal q.nonempty]

theorem Exc.fit {e a y b : W} (p : Exc e) (h : e++y = a++b) (ha : Bal a)
    (hl : a.length < e.length) : a = [] := by
  rcases List.append_eq_append_iff.mp h with ⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩
  · simp at hl
  · exact p.short rfl ha hl

theorem marked_split (w : W) (bw : Bal w) (t : ℕ) (ht : t < w.length) :
    ∃ x e y, Bal x ∧ Exc e ∧ Bal y ∧ w = x++(e++y) ∧
      x.length ≤ t ∧ t < x.length + e.length := by
  induction w using WellFounded.induction (_root_.measure (fun w : W => w.length)).wf generalizing t with
  | h w ih =>
    by_cases h : Exc w
    · exact ⟨[],w,[],bal_nil,h,bal_nil,by simp,by simp,by simpa using ht⟩
    have p : ∃ a b, w = a++b ∧ Bal a ∧ a ≠ [] ∧ b ≠ [] := by
      by_contra! z
      exact h ⟨bw,List.ne_nil_of_length_pos (by omega), z⟩
    obtain ⟨a,b,rfl,ba,pa,pb⟩ := p
    have bb := bw.right ba
    have la := List.length_pos_of_ne_nil pa
    have lb := List.length_pos_of_ne_nil pb
    rw [List.length_append] at ht
    by_cases c : t < a.length
    · obtain ⟨x,e,y,bx,q,by',eq,l,r⟩ := ih a
        (show a.length < (a++b).length by simp;omega) ba t c
      exact ⟨x,e,y++b,bx,q,by'.add bb,by simp [eq],l,r⟩
    · obtain ⟨x,e,y,bx,q,by',eq,l,r⟩ := ih b
        (show b.length < (a++b).length by simp;omega) bb (t-a.length) (by omega)
      exact ⟨a++x,e,y,ba.add bx,q,by',by simp [eq],
        by rw [List.length_append];omega,by rw [List.length_append];omega⟩

theorem marked_unique {x e y a d b : W}
    (bx : Bal x) (p : Exc e) (ba : Bal a) (q : Exc d)
    (s : x++(e++y) = a++(d++b)) (l : a.length < x.length+e.length)
    (r : x.length < a.length+d.length) : x=a ∧ e=d ∧ y=b := by
  rcases List.append_eq_append_iff.mp s with ⟨c,rfl,h⟩|⟨c,rfl,h⟩
  · rw [List.length_append] at l
    have z := p.fit h (ba.right bx) (by omega)
    subst c
    exact ⟨by simp,p.unique q h⟩
  · rw [List.length_append] at r
    have z := q.fit h (bx.right ba) (by omega)
    subst c
    exact ⟨by simp,p.unique q h.symm⟩

end
end Score
