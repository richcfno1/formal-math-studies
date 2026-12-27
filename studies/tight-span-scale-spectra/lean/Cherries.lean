import Line

/-! Read the internal split of two cherries from the labels that survive trimming. -/

namespace SpanScale

/-- The two closed intervals of attachment coordinates cannot overlap.
The inner endpoint of each contributes no spine length to its pendant arm. -/
theorem cherry_intervals {a b c d p q r u H s : ℝ}
    (ab : a ≤ b) (cd : c ≤ d) (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (A : 2*H + |a-b| = p + q + 2*s)
    (B : 2*H + |c-d| = r + u + 2*s)
    (C : 2*H + |a-c| = p + r + 3*s)
    (D : 2*H + |a-d| = p + u + 3*s)
    (E : 2*H + |b-c| = q + r + 3*s)
    (F : 2*H + |b-d| = q + u + 3*s) :
    (c-b = s ∧ q+s = H ∧ r+s = H ∧ s ≤ H) ∨
    (a-d = s ∧ p+s = H ∧ u+s = H ∧ s ≤ H) := by
  rw [abs_of_nonpos (sub_nonpos.mpr ab)] at A
  rw [abs_of_nonpos (sub_nonpos.mpr cd)] at B
  by_cases bc : b ≤ c
  · rw [abs_of_nonpos (sub_nonpos.mpr bc)] at E
    rw [abs_of_nonpos (sub_nonpos.mpr (ab.trans bc))] at C
    rw [abs_of_nonpos (sub_nonpos.mpr (bc.trans cd))] at F
    left
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  have cb := le_of_not_ge bc
  rw [abs_of_nonneg (sub_nonneg.mpr cb)] at E
  by_cases da : d ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr da)] at D
    rw [abs_of_nonneg (sub_nonneg.mpr (cd.trans da))] at C
    rw [abs_of_nonneg (sub_nonneg.mpr (da.trans ab))] at F
    right
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge da))] at D
  linarith

theorem ordered_pair (f : Bool → ℝ) : ∃ a b, a ≠ b ∧ f a ≤ f b := by
  rcases le_total (f false) (f true) with e|e
  · exact ⟨false,true,by decide,e⟩
  exact ⟨true,false,by decide,e⟩

/-- The scale of the trimmed quartet occurs among the host's attachment gaps. -/
theorem cherry_gap {I : Type} (c : I → ℝ) {H s : ℝ} (hs : 0 < s)
    (x : Bool × Bool → I × Bool) (p : Bool × Bool → ℝ)
    (hx : Function.Injective x) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i j, i ≠ j → spine c H (x i) (x j) =
      p i + p j + (if i.1 = j.1 then 2*s else 3*s)) :
    s ≤ H ∧ ∃ i j, |c i - c j| = s := by
  obtain ⟨a,b,ne,ab⟩ := ordered_pair (fun z => c (x (false,z)).1)
  obtain ⟨u,v,ne',uv⟩ := ordered_pair (fun z => c (x (true,z)).1)
  have eq (i j : Bool × Bool) (e : i ≠ j) :
      2*H + |c (x i).1 - c (x j).1| =
        p i + p j + (if i.1 = j.1 then 2*s else 3*s) := by
    rw [← spine_edge c (hx.ne e),h i j e]
  have left := eq (false,a) (false,b) (by simp [ne])
  have right := eq (true,u) (true,v) (by simp [ne'])
  have cross (i j : Bool) :
      2*H + |c (x (false,i)).1 - c (x (true,j)).1| = p (false,i) + p (true,j) + 3*s :=
    eq (false,i) (true,j) (by simp)
  rcases cherry_intervals ab uv hs (hp (false,a)) (hp (false,b)) left right
      (cross a u) (cross a v) (cross b u) (cross b v) with ⟨e,_,_,le⟩|⟨e,_,_,le⟩
  · exact ⟨le,(x (true,u)).1,(x (false,b)).1,by rw [e,abs_of_pos hs]⟩
  exact ⟨le,(x (false,a)).1,(x (true,v)).1,by rw [e,abs_of_pos hs]⟩

end SpanScale
