import Cuts

namespace Tangrams
open List
variable {α β : Type}

/-- Pair off identical elements. Only one copy of each odd type remains. -/
theorem pair_off [DecidableEq α] (xs : List α) :
    ∃ a r : List α, xs.Perm (a ++ a ++ r) ∧ r.Nodup := by
  induction xs with
  | nil => exact ⟨[],[],by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨a,r,h,d⟩ := ih
    by_cases hxr : x ∈ r
    · refine ⟨x :: a,r.erase x,?_,d.erase x⟩
      have p : r.Perm (x :: r.erase x) := perm_cons_erase hxr
      have g := h.trans (p.append_left (a ++ a))
      simp only [append_assoc] at g
      simp only [cons_append,append_assoc]
      exact (g.trans (perm_middle.append_left a)).cons x
    · refine ⟨a,x :: r,?_,nodup_cons.mpr ⟨hxr,d⟩⟩
      exact (h.cons x).trans perm_middle.symm

theorem paired [DecidableEq α] {xs : List α} (he : EvenCounts xs) :
    ∃ a : List α, xs.Perm (a ++ a) := by
  obtain ⟨a,r,h,d⟩ := pair_off xs
  have e : r = [] := by
    cases r with
    | nil => rfl
    | cons x t =>
      have c := count_eq_one_of_mem d (show x ∈ x::t by simp)
      have u := he x
      rw [h.count_eq,count_append,count_append,c] at u
      omega
  rw [e,append_nil] at h
  exact ⟨a,h⟩

/-- Pull a decoration back through a permutation, including repeated equal values. -/
theorem move_tags {xs ys : List α} (e : xs.Perm ys) (f : β → α)
    (tags : List β) (h : tags.map f = ys) :
    ∃ t : List β, t.map f = xs ∧ t.Perm tags := by
  induction e generalizing tags with
  | nil =>
    have : tags = [] := by simpa using h
    exact ⟨tags,this ▸ rfl,Perm.refl _⟩
  | cons a p ih =>
    cases tags with
    | nil => simp at h
    | cons b t =>
      simp only [map_cons, cons.injEq] at h
      obtain ⟨u,g,d⟩ := ih t h.2
      exact ⟨b::u,by rw [map_cons,g,h.1],d.cons b⟩
  | swap a b z =>
    cases tags with
    | nil => simp at h
    | cons x t =>
      cases t with
      | nil => simp at h
      | cons y u =>
        simp only [map_cons, cons.injEq] at h
        exact ⟨y::x::u,by simp only [map_cons,h.1,h.2.1,h.2.2],Perm.swap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨t,h₁,g₁⟩ := ih₂ tags h
    obtain ⟨u,h₂,g₂⟩ := ih₁ t h₁
    exact ⟨u,h₂,g₂.trans g₁⟩

theorem double_join (a b : List α) :
    (a ++ a ++ (b ++ b)).Perm (a ++ b ++ (a ++ b)) := by
  have p : (a ++ b).Perm (b ++ a) := perm_append_comm
  simpa only [append_assoc] using (p.append_right b).append_left a

end Tangrams
