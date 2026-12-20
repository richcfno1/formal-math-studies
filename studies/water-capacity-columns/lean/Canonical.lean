import Mass

/-! Exchangeability moves the distinguished position to the last
position. Reversal exchanges the two sides. -/
namespace Water
open Finset
variable {m N : ℕ} {w : Weight (N+1) m}

theorem high_perm (σ : Equiv.Perm (Fin (N+1))) (f : Word (N+1) m)
    (i j : Fin (N+1)) (d : ℕ) :
    high (f ∘ σ) i d j ↔ high f (σ i) d (σ j) := Iff.rfl

theorem left_event (a : Exchangeable w) (i : Fin (N+1)) (d : ℕ) :
    mass w (dryL i d) = A w d i.val 0 := by
  apply mass_eq a (Equiv.swap i (Fin.last N))
  intro f
  rw [pattern_zero]
  unfold dryL
  apply forall_congr'
  intro j
  by_cases h : j < i
  · have u : j.val < i.val := h
    have z : j ≠ Fin.last N := by simp [Fin.ext_iff]; omega
    simp [h,u,high_perm,Equiv.swap_apply_of_ne_of_ne h.ne z]
  · have u : ¬j.val < i.val := h
    simp [h,u]

theorem right_event (a : Exchangeable w) (i : Fin (N+1)) (d : ℕ) :
    mass w (dryR i d) = A w d (N-i.val) 0 := by
  have e : N-i.val = i.rev.val := by rw [Fin.val_rev]; omega
  rw [e,← left_event a]
  apply mass_eq a Fin.revPerm
  intro f
  unfold dryR dryL
  constructor
  · intro h j u
    have p : i < j.rev := by
      rw [Fin.lt_def,Fin.val_rev]
      rw [Fin.lt_def,Fin.val_rev] at u
      omega
    simpa [high_perm] using h j.rev p
  · intro h j u
    have p : j.rev < i.rev := by
      rw [Fin.lt_def,Fin.val_rev,Fin.val_rev]
      omega
    simpa [high_perm] using h j.rev p

theorem both_event (a : Exchangeable w) (i : Fin (N+1)) (d : ℕ) :
    mass w (dry i d) = A w d N 0 := by
  apply mass_eq a (Equiv.swap i (Fin.last N))
  intro f
  rw [pattern_zero]
  let σ := Equiv.swap i (Fin.last N)
  have z (j : Fin (N+1)) : j.val < N ↔ σ j ≠ i := by
    rw [show i = σ (Fin.last N) from (Equiv.swap_apply_right _ _).symm]
    rw [Ne,σ.injective.eq_iff,Fin.ext_iff]
    simp only [Fin.val_last]
    omega
  constructor
  · intro h j u
    simpa only [high_perm,Equiv.swap_apply_right] using h (σ j) ((z j).mp u)
  · intro h j u
    obtain ⟨k,rfl⟩ := σ.surjective j
    simpa only [high_perm,Equiv.swap_apply_right] using h k ((z k).mpr u)

theorem tail_identity (a : Exchangeable w) {d : ℕ} (h : 0 < d) (i : ℕ) (hi : i ≤ N) :
    tail w d i = (∑ f, w f) + A w d N 0 - A w d i 0 - A w d (N-i) 0 := by
  have e := inclusion w (⟨i,by omega⟩ : Fin (N+1)) h
  rw [both_event a,left_event a,right_event a] at e
  exact e

end Water
