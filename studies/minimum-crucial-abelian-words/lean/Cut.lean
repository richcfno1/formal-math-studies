import Words
namespace Minimum
open List

def Divisible (k : ℕ) (u : Word) := ∀ x, k ∣ u.count x
def Clear (k : ℕ) (w : Word) := ∀ u, u <:+: w → Divisible k u → u=[]

variable {u v w : Word} {x k : ℕ}

theorem prefix_nil (h : u <+: x::w) (a : x ∉ u) : u=[] := by
  obtain ⟨r,e⟩ := h
  cases u with
  | nil => rfl
  | cons b u =>
    simp at e
    exact (a (by simp [e.1])).elim

theorem left_cut (h : u <+: v ++ [x] ++ w) (a : x ∉ u) : u <+: v := by
  obtain ⟨r,e⟩ := h
  rw [append_assoc] at e
  rcases append_eq_append_iff.mp e with ⟨s,h,_⟩|⟨s,h,e⟩
  · exact ⟨s,h.symm⟩
  · have m : s=[] := prefix_nil (w:=w) (x:=x) ⟨r,e.symm⟩ (by
      intro xs
      apply a
      rw [h]
      simp [xs])
    simp [m] at h
    simp [h]

theorem right_cut (h : u <:+ v ++ [x] ++ w) (a : x ∉ u) : u <:+ w := by
  obtain ⟨r,e⟩ := h
  rcases append_eq_append_iff.mp e with ⟨s,h,e⟩|⟨s,h,e⟩
  · have t : s=[] := by
      have p : s.reverse <+: x::v.reverse := by
        have g := congrArg List.reverse h
        simp at g
        exact ⟨r.reverse,g.symm⟩
      have q : s.reverse=[] := prefix_nil p (by
        intro xs
        apply a
        rw [e]
        simpa using Or.inl (b:=x ∈ w) (List.mem_reverse.mp xs))
      simpa using q
    simp [t] at e
    simp [e]
  · exact ⟨s,e.symm⟩

theorem middle_cut (h : u <:+: v ++ [x] ++ w) (a : x ∉ u) :
    u <:+: v ∨ u <:+: w := by
  rw [append_assoc] at h
  rcases infix_append_iff.mp h with g|g|⟨l,r,e,ls,rp⟩
  · exact .inl g
  · right
    obtain ⟨l,r,e⟩ := g
    cases l with
    | nil =>
      simp at e
      have t : u=[] := prefix_nil (w:=w) ⟨r,e⟩ a
      simp [t]
    | cons b l =>
      simp at e
      exact ⟨l,r,by simpa [append_assoc] using e.2⟩
  · have t := prefix_nil (w:=w) (x:=x) rp (by intro hx;apply a;rw [e];simp [hx])
    rw [e,t,append_nil]
    exact .inl ls.isInfix

theorem Divisible.absent (h : Divisible k u) (a : u.count x < k) : x ∉ u :=
  fun h' => (Nat.not_le_of_lt a) (Nat.le_of_dvd (count_pos_iff.mpr h') (h x))

theorem small_clear (h : ∀ x, w.count x<k) : Clear k w := by
  intro u f d
  cases u with
  | nil => rfl
  | cons a u =>
    have l := (f.sublist.count_le a).trans_lt (h a)
    exact (d.absent l (by simp)).elim

theorem merge_clear (a : (v ++ [x] ++ w).count x < k) (l : Clear k v) (r : Clear k w) :
    Clear k (v ++ [x] ++ w) := by
  intro u h d
  rcases middle_cut h (d.absent ((h.sublist.count_le x).trans_lt a)) with m|m
  · exact l u m d
  · exact r u m d

theorem no_runs (h : Clear k w) (pk : 0<k) (i p : ℕ) : ¬Run w k i p := by
  intro r
  let v := (w.drop i).take (k*p)
  have f : v <:+: w :=
    ⟨w.take i,(w.drop i).drop (k*p),by rw [append_assoc];unfold v;rw [take_append_drop,take_append_drop]⟩
  have d : Divisible k v := fun x => ⟨_,(cumulative.mp r).2.2 k le_rfl x⟩
  have g := congrArg List.length (h v f d)
  simp only [v,length_take,length_drop,length_nil] at g
  have := Nat.mul_pos pk r.1
  have := r.2.1
  omega
end Minimum
