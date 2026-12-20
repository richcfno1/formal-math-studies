import Walk
namespace Score
noncomputable section
open Finset

/- Cut a bridge at the earliest return of minimum area. -/
theorem split_low {w : W} (hw : Bal w) :
    ∃ x y, Bal x ∧ Low x ∧ Bal y ∧ Good y ∧ w = x++y := by
  classical
  let s := (range (w.length+1)).filter (fun i => Bal (w.take i))
  let f := fun i => area (w.take i)
  obtain ⟨i,hi,hmin⟩ := exists_min_image s f ⟨0,by simp [s]⟩
  obtain ⟨j,hj,hfirst⟩ := exists_min_image (s.filter (fun j => f j = f i))
    (fun j => j) ⟨i,by simp [hi]⟩
  obtain ⟨js,eq⟩ := mem_filter.mp hj
  have jb := (mem_filter.mp js).2
  let x := w.take j
  let y := w.drop j
  have e : w = x++y := (List.take_append_drop j w).symm
  have b : Bal y := (e ▸ hw : Bal (x++y)).right jb
  have minimize (a c : W) (ha : Bal a) (h : w = a++c) :
      area x ≤ area a ∧ (area a = area x → j ≤ a.length) := by
    have p : w.take a.length = a := by rw [h,List.take_left]
    have hs : a.length ∈ s := by simp [s,p,ha]; rw [h]; simp
    have q : f a.length = area a := by simp only [f,p]
    have r : area x = f i := eq
    refine ⟨by rw [r,← q]; exact hmin _ hs, fun h' => ?_⟩
    exact hfirst _ (mem_filter.mpr ⟨hs,q.trans (h'.trans r)⟩)
  refine ⟨x,y,jb,?_,b,?_,e⟩
  · intro a c h hc hne
    have ha : Bal a := (h ▸ (show Bal x from jb) : Bal (a++c)).left hc
    obtain ⟨p,q⟩ := minimize a (c++y) ha (by rw [e,h,List.append_assoc])
    have hz := congrArg List.length h
    rw [List.length_append] at hz
    have hj' : x.length ≤ j := List.length_take_le _ _
    have r : area x = area a + area c := by rw [h,ha.area]
    have hcp : 0 < c.length := List.length_pos_of_ne_nil hne
    omega
  · intro a c h ha
    have p := (minimize (x++a) c (jb.add ha) (by rw [e,h,List.append_assoc])).1
    rw [jb.area] at p
    exact nonneg_of_le_add_right p

theorem split_unique {x y u v : W} (bx : Bal x) (lx : Low x) (gy : Good y)
    (bu : Bal u) (lu : Low u) (gv : Good v) (h : x++y = u++v) : x = u ∧ y = v := by
  rcases List.append_eq_append_iff.mp h with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩
  · by_cases ha : a = []
    · simp [ha]
    exact False.elim ((lu x a rfl (bu.right bx) ha).not_ge (gy a v rfl (bu.right bx)))
  · by_cases ha : a = []
    · simp [ha]
    exact False.elim ((lx u a rfl (bx.right bu) ha).not_ge (gv a y rfl (bx.right bu)))

theorem Good.append {x y : W} (gx : Good x) (bx : Bal x) (gy : Good y) : Good (x++y) := by
  intro a b h ha
  rcases List.append_eq_append_iff.mp h with ⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩
  · rw [bx.area]
    exact add_nonneg (gx x [] (by simp) bx) (gy c b rfl (ha.right bx))
  · exact gx a c rfl ha

theorem Good.prefix {x y : W} (h : Good (x++y)) : Good x := by
  intro a b e ha
  exact h a (b++y) (by rw [e,List.append_assoc]) ha

theorem before_zero {w x y : W} (h : Good w) (e : w = x++y) (s : 0 ≤ ht x) :
    0 ≤ area x := by
  induction x using List.reverseRecOn generalizing y with
  | nil => exact le_rfl
  | append_singleton u a ih =>
    by_cases p : ht (u++[a]) = 0
    · exact h _ y e p
    rw [ht_add] at p s
    rw [area_add]
    have g : w = u ++ (a::y) := by simpa using e
    cases a <;> simp [area,ht,dn] at p s ⊢ <;> have := ih g (by omega) <;> omega

theorem after_zero {w x y : W} (bw : Bal w) (h : Good w) (e : w = x++y) (s : ht x ≤ 0) :
    0 ≤ area x := by
  induction y generalizing x with
  | nil =>
    rw [List.append_nil] at e
    exact h x [] (by simpa using e) (e ▸ bw)
  | cons a y ih =>
    by_cases p : ht x = 0
    · exact h _ _ e p
    have q : ht (x++[a]) ≤ 0 := by cases a <;> simp [ht] <;> omega
    have v := ih (x:=x++[a]) (by simpa using e) q
    rw [area_add] at v
    cases a <;> simp [area,dn] at v <;> omega

theorem all_good {w : W} (bw : Bal w) (h : Good w) (x y : W) (e : w = x++y) :
    0 ≤ area x := by
  rcases le_total (ht x) 0 with p|p
  · exact after_zero bw h e p
  · exact before_zero h e p

end
end Score
