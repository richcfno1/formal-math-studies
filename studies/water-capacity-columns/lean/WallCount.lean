import Thresholds

/-! Count the columns clearing the threshold for a distinguished letter.
The support criterion also handles laws with missing words. -/
namespace Water
open Finset
open scoped Classical
noncomputable section
variable {N n m r k q d : ℕ} {w : Weight (N+1) m}

def walls (f : Word n m) (i : Fin n) (d : ℕ) := ∑ j, if high f i d j then 1 else 0

theorem walls_perm (σ : Equiv.Perm (Fin n)) (f : Word n m) (i : Fin n) (d : ℕ) :
    walls (f ∘ σ) i d = walls f (σ i) d := by
  apply Fintype.sum_equiv σ
  intro j
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem walls_complete {f : Word (N+1) m} (h : 0 < d) (p : pattern d r k f)
    (t : r+k = N) : walls f (Fin.last N) d = k := by
  let g := fun x : ℕ => if r ≤ x ∧ x < N then 1 else 0
  have e : walls f (Fin.last N) d = ∑ j ∈ range (N+1), g j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    by_cases a : j = Fin.last N
    · subst j
      simp [g,high,h.ne']
    by_cases u : j.val < r
    · simp [g,p.1 j u,not_le.mpr u]
    · have v : j.val < N := by simp [Fin.ext_iff] at a; omega
      simp [g,p.2 j v (by omega),le_of_not_gt u,v]
  rw [e,sum_range_succ]
  have z : g N = 0 := by simp [g]
  rw [z,add_zero,show N = r+k from t.symm,sum_range_add]
  have h₁ : ∑ j ∈ range r, g j = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [g,not_le.mpr (mem_range.mp hj)]
  have h₂ : ∑ j ∈ range k, g (r+j) = ∑ _ ∈ range k, 1 := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    simp [g,show r+j < N by omega]
  rw [h₁,h₂]
  simp

theorem mass_witness {p : Word n m → Prop} {u : Weight n m} (a : ∀ f, 0 ≤ u f) :
    0 < mass u p ↔ ∃ f, 0 < u f ∧ p f := by
  unfold mass
  rw [sum_pos_iff_of_nonneg]
  · simp only [mem_univ,true_and]
    apply exists_congr
    intro f
    by_cases t : p f <;> simp [t]
  · intro f _
    split
    · exact a f
    · exact le_rfl

def Marked (w : Weight (N+1) m) (d q r k : ℕ) :=
  ∃ f, 0 < w f ∧ pattern d r k f ∧ walls f (Fin.last N) d = q

theorem advance (e : Exchangeable w) (t : r+k < N) (a : Marked w d q r k) :
    Marked w d q (r+1) k ∨ Marked w d q r (k+1) := by
  obtain ⟨f,b,c,u⟩ := a
  let x : Fin (N+1) := ⟨r,by omega⟩
  let y : Fin (N+1) := ⟨N-1-k,by omega⟩
  by_cases v : high f (Fin.last N) d x
  · right
    have p : Equiv.swap x y (Fin.last N) = Fin.last N := by
      apply Equiv.swap_apply_of_ne_of_ne <;> simp [x,y,Fin.ext_iff] <;> omega
    refine ⟨f ∘ Equiv.swap x y,by rwa [e],?_,by rwa [walls_perm,p]⟩
    rw [upper _ _ _ _ (by omega)]
    exact (untouched f d r k t).mp ⟨c,v⟩
  · exact .inl ⟨f,b,(low _ _ _ _ (by omega)).mpr ⟨c,v⟩,u⟩

theorem finish {r k : ℕ} (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (h : 0 < d)
    (t : r+k ≤ N) (u : Marked w d q r k) :
    k ≤ q ∧ r+q ≤ N ∧ 0 < A w d (N-q) q := by
  by_cases b : r+k = N
  · obtain ⟨f,v,p,z⟩ := u
    have y := walls_complete h p b
    have l : k = q := y.symm.trans z
    refine ⟨l.le,by omega,(mass_witness a).mpr ⟨f,v,?_⟩⟩
    rwa [← l,show N-k = r by omega]
  · rcases advance e (by omega) u with p|p
    · obtain ⟨i,j,m⟩ := finish e a h (by omega) p
      exact ⟨i,by omega,m⟩
    · obtain ⟨i,j,m⟩ := finish e a h (by omega) p
      exact ⟨by omega,j,m⟩
termination_by N-(r+k)
decreasing_by all_goals omega

end
end Water
