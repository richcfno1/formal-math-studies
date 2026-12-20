import Intermediate.IGridScheduleMiniSpec

/-!
# The data masks for a smaller grid

Use the first 256 integers encoding balanced 16-bit words with prefix 10,
suffix 101 and no constant run of length four. Bits are read low to high.
The kernel verifies the finite tests below.
-/
namespace IGrid.Packets

private def words : List Nat := [
  41565, 41581, 41589, 41629, 41645, 41653, 41657, 41677, 41685, 41689, 41701, 41705, 41757, 41773, 41781, 41785,
  41805, 41813, 41817, 41829, 41833, 41841, 41869, 41877, 41881, 41893, 41897, 41905, 42077, 42093, 42101, 42141,
  42157, 42165, 42169, 42189, 42197, 42201, 42213, 42217, 42269, 42285, 42293, 42297, 42317, 42325, 42329, 42341,
  42345, 42353, 42381, 42389, 42393, 42405, 42409, 42417, 42437, 42441, 42449, 42541, 42549, 42553, 42573, 42581,
  42585, 42597, 42601, 42609, 42637, 42645, 42649, 42661, 42665, 42673, 42693, 42697, 42705, 42773, 42777, 42789,
  42793, 42801, 42821, 42825, 42833, 43165, 43181, 43189, 43193, 43213, 43221, 43225, 43237, 43241, 43293, 43309,
  43317, 43321, 43341, 43349, 43353, 43365, 43369, 43377, 43405, 43413, 43417, 43429, 43433, 43441, 43461, 43465,
  43473, 43565, 43573, 43577, 43597, 43605, 43609, 43621, 43625, 43633, 43661, 43669, 43673, 43685, 43689, 43697,
  43717, 43721, 43729, 43797, 43801, 43813, 43817, 43825, 43845, 43849, 43857, 43913, 43921, 44109, 44117, 44121,
  44133, 44137, 44145, 44173, 44181, 44185, 44197, 44201, 44209, 44229, 44233, 44241, 44309, 44313, 44325, 44329,
  44337, 44357, 44361, 44369, 44425, 44433, 44581, 44585, 44593, 44613, 44617, 44625, 44681, 44689, 45341, 45357,
  45365, 45369, 45389, 45397, 45401, 45413, 45417, 45425, 45453, 45461, 45465, 45477, 45481, 45489, 45509, 45513,
  45521, 45613, 45621, 45625, 45645, 45653, 45657, 45669, 45673, 45681, 45709, 45717, 45721, 45733, 45737, 45745,
  45765, 45769, 45777, 45845, 45849, 45861, 45865, 45873, 45893, 45897, 45905, 45961, 45969, 46157, 46165, 46169,
  46181, 46185, 46193, 46221, 46229, 46233, 46245, 46249, 46257, 46277, 46281, 46289, 46357, 46361, 46373, 46377,
  46385, 46405, 46409, 46417, 46473, 46481, 46629, 46633, 46641, 46661, 46665, 46673, 46729, 46737, 46865, 47245 ]

private def code (x : Nat) : Nat := words.getD x 0

def bit (x j : Nat) : Bool := (code x).testBit j

private def count (x p : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => count x p d + (if bit x (p+d) then 1 else 0)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ x : Fin 256,
    code x < 2^16 ∧ count x 0 16 = 8 ∧
    bit x 0 = true ∧ bit x 1 = false ∧ bit x 14 = false ∧ bit x 15 = true ∧
    (∀ p : Fin 13, count x p 4 % 4 ≠ 0) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem increasing : ∀ x : Fin 255, code x < code (x.val+1) := by decide +kernel

private theorem strict {a b : Nat} (ab : a < b) (small : b < 256) : code a < code b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h : code b < code (b+1) := increasing ⟨b,by omega⟩
    by_cases e : a=b
    · exact e.symm ▸ h
    exact Nat.lt_trans (ih (by omega) (by omega)) h

private theorem inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (eq : ∀ j, j < 16 → bit a j = bit b j) : a=b := by
  have e : code a = code b := by
    rw [← Nat.mod_eq_of_lt (checked ⟨a,ha⟩).1,← Nat.mod_eq_of_lt (checked ⟨b,hb⟩).1]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hj : j < 16
    · exact congrArg (fun x : Bool => decide (j < 16) && x) (eq j hj)
    simp [hj]
  rcases Nat.lt_trichotomy a b with lt|same|gt
  · exact False.elim ((Nat.ne_of_lt (strict lt hb)) e)
  · exact same
  exact False.elim ((Nat.ne_of_lt (strict gt ha)) e.symm)

/-- Each packet records the low eight bits of the supplied symbol. -/
def signal (v : Nat → Nat) (k : Nat) : Bool := bit (v (k/16)%256) (k%16)

theorem at_index (v : Nat → Nat) (i j : Nat) (hj : j < 16) :
    signal v (16*i+j) = bit (v i%256) j := by
  rw [signal,show (16*i+j)/16=i by omega,show (16*i+j)%16=j by omega]

theorem recover {v : Nat → Nat} (a b : Nat)
    (eq : ∀ j, j<16 → signal v (16*a+j) = signal v (16*b+j)) : v a%256 = v b%256 := by
  apply inj (by omega) (by omega)
  intro j hj
  have h := eq j hj
  rwa [at_index _ _ _ hj,at_index _ _ _ hj] at h

theorem start (v : Nat → Nat) (k : Nat) (h : k%16=0) : signal v k = true := by
  rw [signal,h]
  exact (checked ⟨_,Nat.mod_lt _ (by decide)⟩).2.2.1

theorem next (v : Nat → Nat) (k : Nat) (h : k%16=1) : signal v k = false := by
  rw [signal,h]
  exact (checked ⟨_,Nat.mod_lt _ (by decide)⟩).2.2.2.1

theorem before (v : Nat → Nat) (k : Nat) (h : k%16=14) : signal v k = false := by
  rw [signal,h]
  exact (checked ⟨_,Nat.mod_lt _ (by decide)⟩).2.2.2.2.1

theorem last (v : Nat → Nat) (k : Nat) (h : k%16=15) : signal v k = true := by
  rw [signal,h]
  exact (checked ⟨_,Nat.mod_lt _ (by decide)⟩).2.2.2.2.2.1

theorem per {v : Nat → Nat} {T : Nat} (h : ∀ i, v (i+T) = v i) (k : Nat) :
    signal v (k+16*T) = signal v k := by
  rw [signal,signal,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),h]

variable {v : Nat → Nat} {mask : Nat → Nat → Bool} {j : Nat}
    (eq : ∀ k, mask k j = signal v k)

include eq in
private theorem partial_count (i p d : Nat) (h : p+d ≤ 16) :
    weight mask j (16*i+p) d = count (v i%256) p d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [weight,count,eq,Nat.add_assoc,at_index _ _ _ (by omega),ih (by omega)]

include eq in
theorem four (k : Nat) : weight mask j k 4%4 ≠ 0 := by
  by_cases low : k%16 ≤ 12
  · have t := partial_count eq (k/16) (k%16) 4 (by omega)
    rw [Nat.div_add_mod] at t
    rw [t]
    exact (checked ⟨_,Nat.mod_lt _ (by decide)⟩).2.2.2.2.2.2 ⟨k%16,by omega⟩
  simp only [weight,eq,Nat.add_zero]
  rcases (show k%16=13 ∨ k%16=14 ∨ k%16=15 by omega) with h|h|h
  · rw [before v (k+1) (by omega),last v (k+2) (by omega)]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    repeat' first | omega | split
  · rw [before v k (by omega),last v (k+1) (by omega)]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    repeat' first | omega | split
  · rw [last v k (by omega),next v (k+2) (by omega)]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    repeat' first | omega | split

include eq in
theorem net {Q : Nat} (hq : 16 ∣ Q) (i : Nat) : weight mask j (i*Q) Q%4=0 := by
  have add (k a b : Nat) : weight mask j k (a+b) =
      weight mask j k a + weight mask j (k+a) b := by
    induction b with
    | zero => simp [weight]
    | succ b ih => rw [← Nat.add_assoc,weight,weight,ih,Nat.add_assoc,Nat.add_assoc k a b]
  have all (s d : Nat) : weight mask j (16*s) (16*d)%4=0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have cnt : weight mask j (16*(s+d)) 16 = 8 :=
        (partial_count eq (s+d) 0 16 (by decide)).trans
          (checked ⟨_,Nat.mod_lt _ (by decide)⟩).2.1
      rw [Nat.mul_succ,add,← Nat.mul_add,cnt]
      omega
  obtain ⟨d,rfl⟩ := hq
  rw [Nat.mul_left_comm]
  exact all _ _

end IGrid.Packets
