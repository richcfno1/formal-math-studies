import Gain

namespace Randic

open Finset
noncomputable section

variable {E : Graph} {e f : Edge} {x y k m : ℕ} {V : Finset ℕ}

def Short (E : Graph) (x y : ℕ) := ∃ U F, Path E x y U F ∧ F.card ≤ 2

def SmallDiameter (E : Graph) :=
  ∀ x ∈ vertices E, ∀ y ∈ vertices E, Short E x y

theorem one (a : e ∈ E) (s : x ∈ e) (t : y ∈ e) : Short E x y := by
  by_cases l : x = y
  · subst y; exact ⟨_,_,Path.stop _,by simp⟩
  exact ⟨_,_,(Path.stop y).step a s t (by simp [l]) (by simp),by simp⟩

theorem two (h : ¬ Far E x y) : Short E x y := by
  by_contra g
  apply h
  intro e a s f b t v p q
  have ef : e ≠ f := by rintro rfl; exact g (one a s t)
  have xv : x ≠ v := by rintro rfl; exact g (one b q t)
  have vy : v ≠ y := by rintro rfl; exact g (one a s p)
  have xy : x ≠ y := by rintro rfl; exact g (one a s s)
  have j := (Path.stop y).step b q t (by simp [vy]) (by simp)
  exact g ⟨_,_,j.step a s p (by simp [xv,xy]) (by simp [ef]),by simp [ef]⟩

theorem diameter (h : Maximum k m E) (hk : 2 ≤ k) : SmallDiameter E := by
  intro u hu v hv
  exact two (fun p => (h.2 _ (merged p h.1 hk)).not_gt (improvement p h.1 hk hu hv))

theorem paths (h : SmallDiameter E) : Connected (vertices E) E := by
  intro x a y b
  obtain ⟨U,F,p,_⟩ := h x a y b
  exact ⟨U,F,p⟩

theorem allVertices (q : Legal k m V E) (h : Connected V E) (hk : 0 < k) (hm : 0 < m) :
    V = vertices E := by
  obtain ⟨y,b⟩ := support q.2.2 hk hm
  apply Subset.antisymm _ q.2.1
  intro x a
  obtain ⟨U,F,p⟩ := h x a y (q.2.1 b)
  cases p with
  | stop => exact b
  | step _ j l _ _ _ => exact inside j l

theorem wins (h : Maximum k m E) (hk : 2 ≤ k) (hm : 0 < m) (flag : Bool) :
    Wins flag k m (vertices E) E :=
  ⟨⟨support h.1 (by omega) hm,Subset.rfl,h.1⟩,paths (diameter h hk),fun _ H q _ => h.2 H q.2.2⟩

theorem global {flag : Bool} (h : Wins flag k m V E) (hk : 2 ≤ k) (hm : 0 < m) :
    Maximum k m E := by
  obtain ⟨F,g⟩ := realized h.1.2.2
  have a := wins g hk hm flag
  exact ⟨h.1.2.2,fun H q => (g.2 _ q).trans (h.2.2 _ F a.1 (fun _ => a.2.1))⟩

end
end Randic
