import SharpStationary
import BottleneckInverse

/-!
A single experiment recovers every slow-site mask precisely when the initial
gaps all strictly exceed the minimum speed, for nonnegative drift and n at least two.
-/

noncomputable section
namespace Traffic

variable {s v w : ℤ → ℝ} {c δ : ℝ} {n : ℕ}

theorem base_nonpos (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ) (i : ℤ) :
    base s c n i ≤ 0 := by
  have a := contact_le hn hs hδ (constant_floor hn c)
    (show Touch (fun _ => c) c i 0 from ⟨0,le_rfl,rfl⟩)
  exact a

theorem base_step (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ) (i : ℤ) :
    base s c n i = min 0 (s i - c + base s c n (i+1)) := by
  apply le_antisymm
  · refine le_min (base_nonpos hn hs hδ i) ?_
    have a := terminal_flow hn hs hδ (constant_floor hn c)
      (show Cyclic (fun _ => c) n from fun _ => rfl) i
    have b := a.ge.trans (min_le_right _ _)
    unfold terminal at b
    unfold base
    linarith
  · obtain ⟨d,_,_,e⟩ := contact_hit s (constant_floor hn c) i
    cases d with
    | zero => exact (min_le_left _ _).trans_eq e
    | succ d =>
      have a := contact_le hn hs hδ (constant_floor hn c)
        (show Touch (fun _ => c) c (i+1) d from ⟨0,Nat.zero_le _,rfl⟩)
      rw [drift_step] at e
      apply (min_le_right _ _).trans
      unfold base
      linarith

theorem zero_signal (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    {i : ℤ} (a : s i ≤ c) :
    charge s (fun _ => c) c n i = 0 := by
  change s i - c + base s c n (i+1) - base s c n i = 0
  rw [base_step hn hs hδ i, min_eq_right (by linarith [base_nonpos hn hs hδ (i+1)]), sub_self]

theorem base_flat (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (h : ∀ i, c ≤ s i) (i : ℤ) : base s c n i = 0 := by
  refine le_antisymm (base_nonpos hn hs hδ i) ?_
  obtain ⟨d,_,_,e⟩ := contact_hit s (constant_floor hn c) i
  have a (k : ℕ) : 0 ≤ drift s c i k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [drift]; exact add_nonneg ih (sub_nonneg.mpr (h _))
  exact (a d).trans_eq e

def oneFast (n : ℕ) (c : ℝ) (z i : ℤ) : ℝ :=
  if (i-z) % n = 0 then c+1 else c

theorem fast_period (n : ℕ) (c : ℝ) (z : ℤ) : Cyclic (oneFast n c z) n := by
  intro i
  unfold oneFast
  rw [show i+n-z = i-z+n by omega, wrap_mod]

theorem fast_floor (hn : 2 ≤ n) (c : ℝ) (z : ℤ) : FloorSpeed (oneFast n c z) c n := by
  apply floor_periodic (fast_period n c z) _ (z := z+1) _ (by omega)
  · intro i
    unfold oneFast
    split <;> linarith
  · rw [oneFast, show z+1-z = 1 by omega, Int.emod_eq_of_lt (by omega) (by omega),
      ite_eq_right (by omega)]

def Identifies (s : ℤ → ℝ) (c : ℝ) (n : ℕ) : Prop :=
  ∀ v w, FloorSpeed v c n → Cyclic v n → FloorSpeed w c n → Cyclic w n →
    terminal s v c n = terminal s w c n → ∀ i, v i = c ↔ w i = c

theorem identifies_iff (hn : 2 ≤ n) (hs : Loop s c n δ) (hδ : 0 ≤ δ) :
    Identifies s c n ↔ ∀ i, c < s i := by
  have p : 0 < n := by omega
  constructor
  · intro h z
    by_contra! b
    have a := constant_floor p c
    have q : Cyclic (fun _ => c) n := fun _ => rfl
    have e : terminal s (fun _ => c) c n = terminal s (oneFast n c z) c n := by
      rw [mask_iff p hs hδ a q (fast_floor hn c z) (fast_period _ _ _)]
      intro i g
      have u : (i-z) % n ≠ 0 := by
        intro u
        have per : Cyclic s n := ((loop_iff _ _ _ _).mp hs).1
        have cyc (j : ℤ) : s (z+j*n) = s z := by
          induction j using Int.induction_on with
          | zero => simp
          | succ k ih =>
            rw [show z + ((k : ℤ)+1)*n = z + k*n + n by ring, per, ih]
          | pred k ih =>
            rw [← per, show z + (-↑k - 1)*n + n = z + -↑k*n by ring, ih]
        have d : i = z + ((i-z)/n)*n := by
          rw [Int.emod_def, mul_comm] at u
          omega
        have f : s i ≤ c := by rw [d, cyc]; exact b
        linarith [zero_signal p hs hδ f]
      simp [oneFast, u]
    have a' := (h _ _ a q (fast_floor hn c z) (fast_period _ _ _) e z).mp rfl
    simp [oneFast] at a'
  · intro h v w hv hc hw hd e i
    apply (mask_iff p hs hδ hv hc hw hd).mp e
    have a := base_le p hs hδ hv (i+1)
    rw [base_flat p hs hδ (fun j => (h j).le)] at a
    rw [charge, base_flat p hs hδ (fun j => (h j).le)]
    linarith [h i]

end Traffic
