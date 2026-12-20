import Limit.Definition
import Limit.GridClock
import Limit.GridAligned
import Limit.GridOff
import Limit.GridUpper
import Limit.Uniform

namespace LimitWords

theorem circles (k : Nat) (hk : 5 ≤ k) : Circles k := by
  by_cases small : k ≤ 26
  · exact Uniform.all_cases k hk small
  · exact Grid.upper Grid.clocks Grid.aligned Grid.off k (by omega)

theorem infinite (k : Nat) (hk : 5 ≤ k) : ∃ w : Stream k, Safe w :=
  compact (circles k hk)

theorem conjecture_5_4 : Conjecture54 := by
  intro k hk
  obtain ⟨w,hw⟩ := infinite k hk
  exact ⟨w,(safe_iff hk).mp hw⟩

theorem explicit_result (k : Nat) (hk : 5 ≤ k) :
    ∃ w : Nat → Fin k,
      (∀ i r p, 0 < r → LeastPeriod (seg w i r) p →
        (k-1)*r ≤ k*p ∧ ((k-1)*r = k*p → p = k-1)) ∧
      (∀ b, ∀ v : Fin k, ∃ i, b ≤ i ∧ i ≤ b+k ∧ w i = v) ∧
      (∀ b, ∃ i, b ≤ i ∧ i ≤ b+2 ∧ LeastPeriod (seg w i k) (k-1)) := by
  obtain ⟨w,h⟩ := infinite k hk
  obtain ⟨a,c⟩ := (safe_iff hk).mp h
  exact ⟨w,fun i r p hr hp => ⟨a i r p hr hp,c i r p hr hp⟩,all_letters hk h,attained hk h⟩

end LimitWords
