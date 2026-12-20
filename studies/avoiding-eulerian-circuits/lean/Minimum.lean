import Loop

namespace Avoid
variable {V E : Type} {G : Graph V E} {m : ℕ} {v : V} {f p q : ℕ → V}

theorem forced_collision (hf : Circuit G m v f) {a b : ℕ} (w : Loop m f a b)
    {d k : ℕ} (hd : 0 < d) (hk : k = a+d) (hb : b = k+d ∨ b = k+d+1)
    (hp : Circuit G m (f k) p) (hq : Circuit G m (f k) q)
    (l : p 1 = f (k-1)) (r : q 1 = f (k+1)) (avoid : Apart G m p q) : False := by
  have hi := w.last
  have hm : d < m := by omega
  have ep : p d = f a := by
    have h := progress hp (fun i => f (k-i)) hm (by simpa using hp.first) l (by
      intro i pos lt y hy
      rcases two_choices hf w (i := k-i) (by omega) (by omega) hy with e|e
      · right
        rw [e,show k-i-1=k-(i+1) by omega]
      · left
        rw [e,show k-i+1=k-(i-1) by omega])
    rw [show k-d=a by omega] at h
    exact h
  have eq : q d = f (k+d) := by
    apply progress hq (fun i => f (k+i)) hm hq.first r
    intro i pos lt y hy
    rcases two_choices hf w (i := k+i) (by omega) (by omega) hy with e|e
    · left; rw [e,show k+i-1=k+(i-1) by omega]
    · right; exact e
  obtain ⟨ne,na⟩ := avoid d hd hm
  rw [ep,eq,w.closes] at ne na
  rcases hb with h|h
  · exact ne (congrArg f h)
  · rw [h] at na
    exact na (turn (hf.step (k+d) (by omega)))

theorem Apart.flip (h : Apart G m p q) : Apart G m q p := by
  intro i hi hu
  obtain ⟨ne,na⟩ := h i hi hu
  exact ⟨Ne.symm ne,fun he => na (turn he)⟩

/-- An avoiding pair at every start needs at least two excess edges. -/
theorem lower [Fintype V] [Nonempty V] (h : Doubly G m) : Fintype.card V + 2 ≤ m := by
  by_contra! bad
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨f,_,hf,_,_⟩ := h v
  obtain ⟨a,b,w⟩ := get_loop hf (by omega)
  let d := (b-a)/2
  let k := a+d
  have sz := w.size
  have mx := w.last
  have hd : 0 < d := by unfold d; omega
  have hb : b = k+d ∨ b = k+d+1 := by unfold k d; omega
  have hk : k = a+d := rfl
  obtain ⟨p,q,hp,hq,avoid⟩ := h (f k)
  have branches (u : ℕ → V) (hu : Circuit G m (f k) u) : u 1 = f (k-1) ∨ u 1 = f (k+1) := by
    have hs := hu.step 0 (by omega)
    rw [hu.first] at hs
    exact two_choices hf w (by omega) (by omega) hs
  have ne := (avoid 1 (by decide) (by omega)).1
  rcases branches p hp with l|r <;> rcases branches q hq with u|v
  · exact ne (l.trans u.symm)
  · exact forced_collision hf w hd hk hb hp hq l v avoid
  · exact forced_collision hf w hd hk hb hq hp u r avoid.flip
  · exact ne (r.trans v.symm)

end Avoid
