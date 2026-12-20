import Limit.Uniform.MaskProof

namespace Uniform
open LimitWords

def Clean (u : Bits) : Prop := ∀ i, (u i || u (i+1)) = true

theorem mem_binary (x : Bool) : x ∈ binary := by cases x <;> simp [binary]

theorem Loop.good_of_start {a m : Nat} {s : States} {u : Bits}
    (hl : Loop a m u s) (pos : 0 < m)
    (ok : ∀ i, i < m → ∀ p, 0 < p → p < m → ¬ Match (read s) i p (cap a p+1)) :
    Good a m s := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < m
    · exact ok i small
    intro p hp hpm hm
    apply ih (i-m) (by omega) p hp hpm
    intro j hj
    have h := hm j hj
    unfold read at h ⊢
    rw [show i+j = i-m+j+m by omega, show i+p+j = i-m+p+j+m by omega,
      hl.ret _ 0 (by omega), hl.ret _ 0 (by omega)] at h
    exact h

namespace Config
variable {c : Config}

theorem pack_at (h : c.Algebra) (u : Bits) (k i : Nat) (hi : i < c.q*k) :
    (c.pack u k).testBit i = c.expand u i := by
  have lt : i/c.q < k := (Nat.div_lt_iff_lt_mul h.qpos).mpr (by rwa [Nat.mul_comm])
  simp only [pack, bit_packed h.qpos, lt, decide_true, Bool.true_and]
  rfl

theorem pair_at (h : c.Algebra) (u : Bits) (b j : Nat) (hj : j < c.q*2) :
    c.expand u (c.q*b + j) = c.expand (bitPair (u b) (u (b+1))) j := by
  have ht : j/c.q < 2 := (Nat.div_lt_iff_lt_mul h.qpos).mpr (by rwa [Nat.mul_comm])
  unfold expand bitPair
  rw [Nat.mul_add_div h.qpos, Nat.mul_add_mod]
  have small (z : Nat) : z < 2 → z = 0 ∨ z = 1 := by omega
  rcases small _ ht with h0 | h1
  · simp [h0]
  · simp [h1]

theorem sliding (h : c.Algebra) (u : Bits) (i j : Nat) (hj : j ≤ c.q) :
    c.expand u (i+j) =
      c.expand (bitPair (u (i/c.q)) (u (i/c.q+1))) (i%c.q+j) := by
  have hi := Nat.mod_lt i h.qpos
  rw [← pair_at h _ _ _ (by omega), ← Nat.add_assoc, Nat.div_add_mod]

theorem clean_base (h : c.Checked) : Clean c.base := by
  intro i
  have hv := h.avoids
  rw [avoidsTest, Bool.and_eq_true] at hv
  have t := List.all_eq_true.mp hv.1
    (i%c.m) (List.mem_range.mpr (Nat.mod_lt i h.alg.mpos))
  simpa only [base, Nat.mod_mod, Nat.mod_add_mod] using t

theorem clean_expand (h : c.Checked) {u : Bits} (hu : Clean u) :
    Clean (c.expand u) := by
  intro i
  have hv := h.avoids
  rw [avoidsTest, Bool.and_eq_true] at hv
  have ht := hv.2
  have t := List.all_eq_true.mp
    (List.all_eq_true.mp ht _ (mem_binary (u (i/c.q)))) _ (mem_binary (u (i/c.q+1)))
  rw [ite_eq_left (hu _)] at t
  have e := List.all_eq_true.mp t (i%c.q) (List.mem_range.mpr (Nat.mod_lt i h.alg.qpos))
  have hp := h.alg.qpos
  rw [sliding h.alg _ i 1 (by omega), show c.expand u i =
    c.expand (bitPair (u (i/c.q)) (u (i/c.q+1))) (i%c.q) from
      sliding h.alg u i 0 (by omega)]
  exact e

theorem good_base (h : c.Checked) : Good c.a c.m c.start := by
  obtain ⟨ps, hps⟩ := h.base
  have ht := base_loop h.alg
  apply ht.good_of_start h.alg.mpos
  intro i hi p hp hpm hm
  apply sample_safe (b := 0) h.alg.apos hps ht.toTracks _ hi hp hpm
  · simpa using hm
  · intro j hj
    rw [bit_packed (by decide : 0 < 1)]
    simp only [Nat.zero_add, Nat.div_one, Nat.mod_one, decide_eq_true hj, Bool.true_and]
    cases c.base j <;> decide

theorem good_first (h : c.Checked) :
    Good c.a (c.q*c.m) (c.lift c.base c.start) := by
  obtain ⟨ps,hps⟩ := h.first
  have ht := lift_loop h.alg (base_loop h.alg)
  apply ht.good_of_start (Nat.mul_pos h.alg.qpos h.alg.mpos)
  intro i hi p hp hpm hm
  apply sample_safe (b := 0) h.alg.apos hps ht.toTracks _ hi hp hpm
  · simpa using hm
  · intro j hj
    rw [Nat.zero_add, pack_at h.alg _ _ _ hj]

theorem pair_test (h : c.Checked) (x y : Bool) (ok : (x || y) = true) :
    ∃ ps, c.pairTest x y ps = true := by
  cases x <;> cases y
  · contradiction
  · exact h.pair01
  · exact h.pair10
  · exact h.pair11

/-- The local comparison at every start lies in two adjacent second-level blocks. -/
theorem short (h : c.Checked) {u : Bits} {s : States} (hu : Clean u)
    (ht : Tracks c.a (c.expand (c.expand u)) s)
    (i p : Nat) (hp : 0 < p) (hp' : p < c.limit) :
    ¬ Match (read s) i p (cap c.a p+1) := by
  let b := i / (c.q*c.q)
  obtain ⟨ps,hps⟩ := pair_test h _ _ (hu b)
  have pos := h.alg.qpos
  have e : ∀ j, j < c.q * (2*c.q) →
      c.expand (c.expand u) (c.q*c.q*b + j) =
        (c.pack (c.expand (bitPair (u b) (u (b+1)))) (2*c.q)).testBit j := by
    intro j hj
    have lt : j/c.q < c.q*2 :=
      (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm c.q 2, Nat.mul_comm (2*c.q)]; exact hj)
    rw [pack_at h.alg _ _ _ hj, Nat.mul_assoc]
    change c.block (c.expand u ((c.q*(c.q*b)+j)/c.q)) ((c.q*(c.q*b)+j)%c.q) =
      c.block (c.expand (bitPair _ _) (j/c.q)) (j%c.q)
    rw [Nat.mul_add_div pos, Nat.mul_add_mod, pair_at h.alg _ b _ lt]
  have no := sample_safe h.alg.apos hps ht e
    (Nat.mod_lt i (Nat.mul_pos pos pos)) hp hp'
  simpa only [b, Nat.div_add_mod] using no

end Config
end Uniform
