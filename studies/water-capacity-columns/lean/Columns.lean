import Transforms

namespace Water
open Finset

variable {N m n i j : ℕ} {w : Weight (N+1) m}

theorem total_signs (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) : Signs N (total w) :=
  transform_signs e a (u := fun d => d) (fun _ _ h => Nat.cast_le.mpr h)

theorem strict_total (e : Exchangeable w) (a : ∀ f, 0 < w f) (p : 2 ≤ m) :
    StrictSigns N (total w) :=
  strict_transform e a (u := fun d => d) (fun _ _ h => Nat.cast_le.mpr h)
    ⟨0,p,by norm_num⟩

theorem uniform (p : 2 ≤ m) : StrictSigns N (total (fun _ : Word (N+1) m => 1)) :=
  strict_total (fun _ _ => rfl) (fun _ => one_pos) p

theorem bridge (a : 1 ≤ j) (b : j ≤ n) :
    (g n j : ℝ) = total (fun _ : Word n n => 1) (j-1) := by
  have h : j-1 < n := by omega
  simp [g,a,b,total,atCol,h]

theorem all_columns (p : 2 ≤ n) (a : 1 ≤ i) (b : i ≤ n) (c : 1 ≤ j) (d : j ≤ n) :
    g n i < g n j ↔ min (i-1) (n-i) < min (j-1) (n-j) := by
  cases n with
  | zero => omega
  | succ N =>
    rw [← Nat.cast_lt (α := ℝ),bridge a b,bridge c d]
    rw [(uniform (N := N) p).compare (by omega) (by omega)]
    omega

theorem paper (i j n : ℕ) (a : 2 ≤ i) (b : i < j) (c : 2*j ≤ n+1) :
    g n i < g n j :=
  (all_columns (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)

theorem main : Conjecture := fun n j k _ a b c => paper j k n a b c

end Water
