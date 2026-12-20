import Limit.Uniform.Cert

namespace Uniform
open LimitWords

theorem bit_low (n i : Nat) : (low n).testBit i = decide (i < n) := by
  rw [low, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem bit_packed {q : Nat} (hq : 0 < q) (f : Nat → Nat) (k i : Nat) :
    (packed q f k).testBit i =
      (decide (i/q < k) && (f (i/q)).testBit (i%q)) := by
  induction k with
  | zero => simp [packed]
  | succ k ih =>
    rw [packed, Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_and, bit_low]
    have lt : i/q < k ↔ i < q*k := by rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm k]
    have ls : i/q < k+1 ↔ i < q*k+q := by
      rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm (k+1), Nat.mul_succ]
    by_cases h : i/q < k
    · simp [h, show i/q < k+1 by omega, show ¬ i ≥ q*k by omega]
    by_cases e : i/q = k
    · have he : i-q*k = i%q := by
        have ht := Nat.div_add_mod i q
        rw [e] at ht
        omega
      simp [e, he, show i ≥ q*k by omega, Nat.mod_lt i hq]
    · simp [h, show ¬ i/q < k+1 by omega, show ¬ i-q*k < q by omega]

private theorem swap_step :
    ∀ x y X Y b : Bool, (((X ^^ x ^^ ((x ^^ y) && b)) ||
        (Y ^^ y ^^ ((x ^^ y) && b))) = false) →
    X = (if b then y else x) ∧ Y = (if b then x else y) := by
  decide

theorem Plane.next {z : Plane} {a bits len : Nat} (ok : z.valid a bits len = true)
    (i : Nat) (hi : i < len) :
    z.visible.testBit (i+a) = (if bits.testBit i then z.hidden.testBit i else z.visible.testBit i) ∧
    z.hidden.testBit (i+1) = (if bits.testBit i then z.visible.testBit i else z.hidden.testBit i) := by
  unfold Plane.valid at ok
  have e := congrArg (fun d : Nat => d.testBit i) (beq_iff_eq.mp ok)
  simp only [Nat.testBit_and, bit_low, decide_eq_true hi, Bool.and_true,
    Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.zero_testBit,
    Nat.add_comm a i, Nat.add_comm 1 i] at e
  exact swap_step _ _ _ _ _ e

/-- Each verified plane is a projection of the actual output. No obligation
to trust, or even fix, the initial names of the letters is necessary. -/
theorem Plane.project {z : Plane} {a bits len b : Nat} {u : Bits} {s : States}
    (ha : 0 < a) (ok : z.valid a bits len = true)
    (ht : Tracks a u s) (hu : ∀ i, i < len → u (b+i) = bits.testBit i) :
    ∃ paint : Nat → Bool, ∀ i, i ≤ len → paint (read s (b+i)) = z.visible.testBit i := by
  let init := fun x => if x < a then z.visible.testBit x else z.hidden.testBit 0
  have chooseColor (y : Nat) : ∃ bit, ∀ x, x ≤ a → s b x = y → bit = init x := by
    by_cases h : y ≤ a
    · obtain ⟨w, hw, he⟩ := (ht.bij b).onto y h
      refine ⟨init w, fun x hx ex => ?_⟩
      exact congrArg init ((ht.bij b).inj w x hw hx (he.trans ex.symm))
    · exact ⟨false, fun x hx ex => False.elim (h (ex ▸ (ht.bij b).bound _ hx))⟩
  let paint := fun y => Classical.choose (chooseColor y)
  have hs (i : Nat) (hi : i ≤ len) : ∀ x, x ≤ a →
      paint (s (b+i) x) =
        if x < a then z.visible.testBit (i+x) else z.hidden.testBit i := by
    induction i with
    | zero =>
      intro x hx
      simpa only [Nat.add_zero, Nat.zero_add] using
        (Classical.choose_spec (chooseColor (s b x)) x hx rfl)
    | succ i ih =>
      intro x hx
      have hlt : i < len := by omega
      rw [← Nat.add_assoc, ht.step _ _ hx, hu i hlt,
        ih (by omega) _ ((tau_perm a ha _).bound _ hx)]
      have hn := Plane.next ok i hlt
      unfold tau
      by_cases h : x+1 < a
      · simp only [h, ite_true, show x < a by omega, show i+1+x = i+(x+1) by omega]
      by_cases h' : x < a
      · rw [ite_eq_right h, ite_eq_left h', ite_eq_left h',
          show i+1+x = i+a by omega, hn.1]
        cases bits.testBit i <;> simp [ha]
      · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h', hn.2]
        cases bits.testBit i <;> simp [ha]
  exact ⟨paint, fun i hi => by simpa [read, ha] using hs i hi 0 (by omega)⟩

private theorem diff_zero {ps : List Plane} {p i : Nat}
    (eq : ∀ z ∈ ps, z.visible.testBit i = z.visible.testBit (i+p)) :
    (diff p ps).testBit i = false := by
  induction ps with
  | nil => simp [diff]
  | cons z rest ih =>
    have hz := eq z (by simp)
    rw [diff, Nat.testBit_or, ih (fun x hx => eq x (by simp [hx])),
      Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm p i, ← hz]
    simp

private theorem spread_zero {d : Nat} (i k fuel : Nat)
    (zero : ∀ j, j ≤ k → d.testBit (i+j) = false) :
    (spread d k fuel).testBit i = false := by
  induction fuel generalizing i k with
  | zero => exact zero 0 (by omega)
  | succ f ih =>
    rw [spread]
    split
    · exact zero 0 (by omega)
    rw [Nat.testBit_or, Nat.testBit_shiftRight, ih i _ (fun j hj => zero j (by omega)),
      ih (k-k/2+i) _ (fun j hj => by
        rw [show k-k/2+i+j = i+(k-k/2+j) by omega]
        exact zero _ (by omega))]
    rfl

theorem sample_safe {a bits len starts stop b : Nat} {ps : List Plane}
    {u : Bits} {s : States} (ha : 0 < a)
    (test : sample ps a bits len starts stop = true)
    (ht : Tracks a u s) (hu : ∀ i, i < len → u (b+i) = bits.testBit i)
    {i p : Nat} (hi : i < starts) (hp : 0 < p) (hp' : p < stop) :
    ¬ Match (read s) (b+i) p (cap a p+1) := by
  intro hm
  simp only [sample, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨⟨fit, valid⟩, all⟩ := test
  have result := List.all_eq_true.mp all p (List.mem_range.mpr hp')
  simp only [show (p == 0) = false by simp [Nat.ne_of_gt hp], Bool.false_or, covers] at result
  have cert := congrArg (fun z : Nat => z.testBit i) (beq_iff_eq.mp result)
  have hz : (spread (diff p ps) (cap a p) 9).testBit i = false := by
    apply spread_zero
    intro j hj
    apply diff_zero
    intro z hmem
    obtain ⟨paint, hpaint⟩ := Plane.project ha (List.all_eq_true.mp valid z hmem) ht hu
    have hle : cap a p ≤ stop/a := Nat.le_trans (cap_le _ _) (Nat.div_le_div_right (by omega))
    rw [← hpaint _ (by omega), ← hpaint _ (by omega),
      ← Nat.add_assoc, show b+(i+j+p) = b+i+p+j by omega]
    exact congrArg paint (hm j (by omega))
  simp [Nat.testBit_and, bit_low, hi, hz] at cert

end Uniform
