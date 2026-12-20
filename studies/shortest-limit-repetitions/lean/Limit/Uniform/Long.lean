import Limit.Uniform.Local

namespace Uniform
open LimitWords

theorem Tracks.advance {a : Nat} {u : Bits} {s : States} (h : Tracks a u s)
    (i d x : Nat) (lt : x+d < a) : s (i+d) x = s i (x+d) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, h.step _ _ (by omega), tau, ite_eq_left (by omega),
      ih _ (by omega), show x+1+d = x+(d+1) by omega]

theorem Tracks.at_slot {a : Nat} {u : Bits} {s : States} (h : Tracks a u s)
    (i j : Nat) (lt : j < a) : read s (i+j) = s i j := by
  simpa only [read, Nat.zero_add] using h.advance i j 0 (by omega)

/-- The a visible entries of a permutation determine its hidden entry too. -/
theorem Tracks.equal_states {a : Nat} {u : Bits} {s : States} (h : Tracks a u s)
    {i p t : Nat} (hm : Match (read s) i p t) (j : Nat) (hj : j+a ≤ t)
    (x : Nat) (hx : x ≤ a) : s (i+j) x = s (i+p+j) x := by
  have vis (y : Nat) (hy : y < a) : s (i+j) y = s (i+p+j) y := by
    have ht := hm (j+y) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc, h.at_slot _ _ hy, h.at_slot _ _ hy] at ht
    exact ht
  by_cases hs : x < a
  · exact vis x hs
  obtain ⟨y,hy,he⟩ := (h.bij (i+p+j)).onto _ ((h.bij (i+j)).bound _ hx)
  by_cases hv : y < a
  · have := (h.bij (i+j)).inj y x hy hx ((vis y hv).trans he)
    omega
  · rw [show y = x by omega] at he
    exact he.symm

theorem Tracks.equal_bits {a : Nat} {u : Bits} {s : States} (h : Tracks a u s)
    (ha : 0 < a) {i p t k : Nat} (hm : Match (read s) i p t)
    (hk : k+a ≤ t) : Match u i p k := by
  intro j hj
  have e := h.equal_states hm (j+1) (by omega) (a-1) (by omega)
  rw [← Nat.add_assoc, ← Nat.add_assoc, h.step _ _ (by omega), h.step _ _ (by omega),
    h.equal_states hm j (by omega) _ ((tau_perm _ ha _).bound _ (by omega))] at e
  have eq := (h.bij (i+p+j)).inj _ _
    ((tau_perm _ ha _).bound _ (by omega)) ((tau_perm _ ha _).bound _ (by omega)) e
  simp only [tau, show a-1+1 = a by omega, Nat.lt_irrefl, show a-1 < a by omega,
    ite_false, ite_true] at eq
  cases hu : u (i+j) <;> cases hv : u (i+p+j) <;> simp [hu,hv] at eq ⊢ <;> omega

namespace Config

variable {c : Config}

/-- The q bits beginning at any position are represented by its two-block tag. -/
theorem tag_at (h : c.Algebra) (u : Bits) (i j : Nat) (hj : j < c.q) :
    (c.tag (i%c.q) (u (i/c.q)) (u (i/c.q+1))).testBit j = c.expand u (i+j) := by
  have hi := Nat.mod_lt i h.qpos
  rw [tag, Nat.testBit_and, Nat.testBit_shiftRight, bit_low, decide_eq_true hj,
    Bool.and_true, pack_at h _ _ _ (by omega), sliding h u i j (by omega)]

theorem aligned (h : c.Checked) (u : Bits) (i : Nat) (b : Bool)
    (eq : ∀ j, j < c.q → c.expand u (i+j) = c.block b j) : i%c.q = 0 := by
  have ht : c.tag (i%c.q) (u (i/c.q)) (u (i/c.q+1)) = c.tag 0 b b := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < c.q
    · rw [tag_at h.alg _ _ _ hj, eq _ hj, tag, Nat.testBit_and, bit_low,
        decide_eq_true hj, Bool.and_true, Nat.testBit_shiftRight, Nat.zero_add,
        pack_at h.alg _ _ _ (by omega)]
      simp [expand, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, bitPair]
    · simp [tag, Nat.testBit_and, bit_low, hj]
  have check := List.all_eq_true.mp h.sync (i%c.q)
    (List.mem_range.mpr (Nat.mod_lt i h.alg.qpos))
  apply Decidable.byContradiction
  intro ne
  simp only [show (i%c.q == 0) = false by simp [ne], Bool.false_or] at check
  have hit := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check _ (mem_binary (u (i/c.q))))
      _ (mem_binary (u (i/c.q+1)))) _ (mem_binary b)
  simp [ht] at hit

theorem next_boundary (q i : Nat) (hq : 0 < q) :
    ∃ r s, s < q ∧ i+s = q*r := by
  have hi := Nat.div_add_mod i q
  have hj := Nat.mod_lt i hq
  by_cases e : i%q = 0
  · exact ⟨i/q,0,hq,by omega⟩
  · exact ⟨i/q+1,q-i%q,by omega,by rw [Nat.mul_succ]; omega⟩

theorem sync (h : c.Checked) (u : Bits) (i p : Nat)
    (hm : Match (c.expand u) i p (2*c.q)) : p%c.q = 0 := by
  obtain ⟨r,k,hk,he⟩ := next_boundary c.q i h.alg.qpos
  have hit : (c.q*r+p)%c.q = 0 := by
    apply aligned h u _ (u r)
    intro j hj
    have eq := hm (k+j) (by omega)
    rw [← Nat.add_assoc, he, show i+p+(k+j) = c.q*r+p+j by omega] at eq
    rw [← eq, expand, Nat.mul_add_div h.alg.qpos, Nat.div_eq_of_lt hj,
        Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rwa [Nat.mul_add_mod] at hit

theorem unlift (h : c.Algebra) {u : Bits} {s : States} (x y : Nat)
    (e : ∀ z, z ≤ c.a → c.lift u s (c.q*x) z = c.lift u s (c.q*y) z)
    (z : Nat) (hz : z ≤ c.a) : s x z = s y z := by
  obtain ⟨k,hk,he⟩ := h.ren_perm.onto z hz
  simpa only [lift, Nat.mul_div_cancel_left _ h.qpos, Nat.mul_mod_right, flow, id_eq,
    he] using e k hk

/-- Move to the next aligned slot. Far enough into the parent comparison,
each requested parent symbol is one of the visible entries of a matched state. -/
theorem room {q a k r j : Nat} (hq : 2 ≤ q) (ha : 3 ≤ a) (hk : k < q)
    (hp : a+2*q ≤ cap a (q*r)+1) (hj : j < cap a r+1) :
    ∃ d, d ≤ j ∧ j-d < a ∧ k+q*d+a ≤ cap a (q*r)+1 := by
  by_cases h : j < a
  · exact ⟨0, by omega, by omega, by rw [Nat.mul_zero]; omega⟩
  let d := j+1-a
  have he : j = d+1+(a-2) := by unfold d; omega
  have hmul : q*j ≤ q*r/a := by
    have jl : j ≤ r/a := Nat.le_trans (Nat.le_of_lt_succ hj) (cap_le _ _)
    have ja := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp jl
    apply (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left q ja
  have hl := Nat.mul_le_mul_right (a-2) hq
  have lower := div_le a (q*r)
  rw [Nat.two_mul] at hl
  rw [he, Nat.mul_add, Nat.mul_succ] at hmul
  refine ⟨d, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

theorem long (h : c.Checked) (ha : 3 ≤ c.a)
    {m : Nat} {u : Bits} {s : States} (hu : Loop c.a m u s)
    (safe : Good c.a m s) (i p : Nat) (hp : 0 < p) (hp' : p < c.q*m)
    (large : c.limit ≤ p) : ¬ Match (read (c.lift u s)) i p (cap c.a p+1) := by
  intro hm
  have pos := h.alg.qpos
  have ht := (lift_loop h.alg hu).toTracks
  have size : c.a+2*c.q ≤ cap c.a p+1 := by
    apply Nat.le_trans _ (div_le _ _)
    exact (Nat.le_div_iff_mul_le h.alg.apos).mpr (by rw [Nat.mul_comm]; exact large)
  have hs := sync h u i p (ht.equal_bits h.alg.apos hm (by rw [Nat.add_comm]; exact size))
  let R := p/c.q
  have hR : p = c.q*R := by simpa [R, hs] using (Nat.div_add_mod p c.q).symm
  have lR : 0 < R := Nat.pos_of_ne_zero (fun hz => by rw [hR,hz,Nat.mul_zero] at hp; omega)
  have uR : R < m := (Nat.mul_lt_mul_left pos).mp (hR ▸ hp')
  obtain ⟨r,k,hk,he⟩ := next_boundary c.q i pos
  apply safe r R lR uR
  intro j hj
  obtain ⟨d,hd,hjd,fit⟩ := room h.alg.qge ha hk (by rw [← hR]; exact size) hj
  rw [← hR] at fit
  have eq : ∀ z, z ≤ c.a → c.lift u s (c.q*(r+d)) z = c.lift u s (c.q*(r+R+d)) z := by
    intro z hz
    have e := ht.equal_states hm _ fit z hz
    rw [Nat.mul_add, Nat.mul_add c.q (r+R), Nat.mul_add c.q r R, ← he, ← hR]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using e
  rw [show r+j = r+d+(j-d) by omega, show r+R+j = r+R+d+(j-d) by omega,
    hu.at_slot _ _ hjd, hu.at_slot _ _ hjd]
  exact unlift h.alg _ _ eq _ (by omega)

end Config
end Uniform
