import Recurrence

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem separated (h : 2≤m) (b : m≤20) : chain 7 (m-2)+1<chain 7 m := by
  interval_cases m <;> decide +kernel

theorem isolate (p : Source (band 7 2) a) (b : m≤20) (e : Agreement a 7 m)
    (h : Legal (band 7 2) m L) (r : m%5≠1) (v : m-1∉L) :
    (∑ i ∈ L,a i)+1 ≠ chain 7 m := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    intro z
    by_cases t : m=0
    · subst m
      rw [chain] at z
      omega
    by_cases u : m∈L
    case neg =>
      have d := down (down h u) v
      rw [show m-1-1=m-2 by omega] at d
      have w := dominates p (by decide) d (fun i l x => e i l (by omega))
      have := separated (by omega) b
      omega
    have w := drop h u
    have f : m-(7-2)-1∉L.erase m := by
      intro g
      have d := (w.1 _ g).1
      have := gap h (mem_of_mem_erase g) u (by omega)
      omega
    rw [unroll (by decide : 3≤7),← e m (by omega) le_rfl,← sum_erase_add _ _ u] at z
    exact ih _ (by omega) (by omega) (fun i l x => e i l (by omega)) w (by omega) f (by omega)

theorem near (h : 17≤m) (b : m≤20) :
    chain 7 m=term 7 (m+2)+1 ∧ chain 7 (m-1)<term 7 (m+2) := by
  interval_cases m <;> decide +kernel

theorem safe_seven (p : Source (band 7 2) a) (h : 8≤m) (b : m≤20) : Safe a 7 m := by
  by_cases r : m≤16
  · apply safe_of_span p (by decide)
    interval_cases m <;> decide +kernel
  obtain ⟨u,t⟩ := near (by omega) b
  rintro e ⟨L,w,z⟩
  have v : m∈L := by
    by_contra f
    have := dominates p (by decide) (down w f) (fun i q y => e i q (by omega))
    omega
  have q : m-1∉L := by
    intro g
    have := gap w g v (by omega)
    omega
  exact isolate p b e w (by omega) q (by omega)

theorem prefix_ok (p : Source (band 7 2) a) : Agreement a 7 22 :=
  agreement p (by decide) (fun _ h b => safe_seven p h (by omega))

theorem before_failure (p : Source (band 7 2) a) (b : 9≤n) (t : n<22) :
    a (n+1)=a n+a (n-7) := by
  have e := prefix_ok p
  rw [e (n+1) (by omega) (by omega),step b,e n (by omega) (by omega),e (n-7) (by omega) (by omega)]

end
end Lid
