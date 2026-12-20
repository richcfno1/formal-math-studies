import Certificates
import Answer

namespace Grid

set_option maxHeartbeats 6000000

def masks2 : List ℕ := [
  0xc]

theorem lower2 : 1 ≤ count 2 :=
  lower_of_certify (s:=masks2) (by decide) (by decide +kernel)

def masks4 : List ℕ := [
  0x4182,
  0x3883]

theorem lower4 : 2 ≤ count 4 :=
  lower_of_certify (s:=masks4) (by decide) (by decide +kernel)

def masks8 : List ℕ := [
  0x484310842108c212,
  0x33808c21218c8033,
  0x4411900660098822,
  0x2481184242188124]

theorem lower8 : 4 ≤ count 8 :=
  lower_of_certify (s:=masks8) (by decide) (by decide +kernel)

def masks16 : List ℕ := [
  0x2424818118184242424218188181242424248181181842424242181881812424,
  0x4224188180982602206289080909606006069090109146044064190181182442,
  0x333380008ccc20012331880488c42211221188c48804233120018ccc80003333,
  0x2444811119104046464010199180042664200189980802626202089888812224,
  0x4244181181902406246081091908406246021098908106246024098188182242,
  0x4444111191100446644001199900006666000099988002266220088988882222,
  0x488842231220908c0481643001069840021960800c26812031090448c4421112,
  0x2244881109906006066090091188442244221188900906606006099088112244]

theorem lower16 : 8 ≤ count 16 :=
  lower_of_certify (s:=masks16) (by decide) (by decide +kernel)

theorem atLeast (k : ℕ) (hk : 1 ≤ k) : 2^(k-1) ≤ count (2^k) := by
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ 5 ≤ k by omega) with rfl|rfl|rfl|rfl|h
  · exact lower2
  · exact lower4
  · exact lower8
  · exact lower16
  · exact (eventual k h).le

end Grid
