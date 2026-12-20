import Affine

noncomputable section
namespace Rainbow
open scoped Classical
open Function


def powerMinus (p k : ℕ) : Equation (ZMod p) := fun x y z => x-y=z^k
def powerPlus (p k : ℕ) : Equation (ZMod p) := fun x y z => x+y=z^k

/-- The conjecture on page 16 of INTEGERS 24 (2024), A105. -/
def conjecture : Prop :=
  ∀ (p k : ℕ) [Fact (Nat.Prime p)], 2 ≤ k → rb (powerMinus p k) = rb (powerPlus p k)

variable {p k r : ℕ}

theorem power_pulse [Fact (Nat.Prime p)] (hk : 0 < k) (hd : p-1 ∣ k) (z : ZMod p) :
    z^k=pulse z := by
  by_cases hz : z=0
  · subst z;rw [zero_pow hk.ne',pulse_zero]
  obtain ⟨t,rfl⟩ := hd
  rw [pow_mul,ZMod.pow_card_sub_one_eq_one hz,one_pow,pulse_nonzero hz]

theorem power_eq [Fact (Nat.Prime p)] (hk : 0 < k) (hd : p-1 ∣ k) :
    powerMinus p k = minus p ∧ powerPlus p k = plus p := by
  constructor <;> funext x y z <;> simp only [powerPlus,powerMinus,minus,plus,power_pulse hk hd]

theorem power_numbers [Fact (Nat.Prime p)] (hp : 3 ≤ p) (hk : 0 < k) (hd : p-1 ∣ k) :
    rb (powerMinus p k)=3 ∧ rb (powerPlus p k)=2+(p+1)/4 := by
  rw [(power_eq hk hd).1,(power_eq hk hd).2]
  exact ⟨rb_minus (by omega),rb_plus hp⟩

theorem power_count [Fact (Nat.Prime p)] (hk : 0 < k) (hd : p-1 ∣ k) (hr : 3 ≤ r) :
    Fintype.card (Exact (powerPlus p k) r) =
      (totals (last p) r).1 + (totals (last p) r).2 := by
  rw [(power_eq hk hd).2]
  exact enumerate hr

theorem scaled [Fact (Nat.Prime p)] (hp : 3 ≤ p) (hk : 0 < k) (hd : p-1 ∣ k)
    {a : ZMod p} (ha : a≠0) :
    rb (fun x y z => x-y=a*z^k)=3 ∧ rb (fun x y z => x+y=a*z^k)=2+(p+1)/4 := by
  have he := affine_numbers hp (isUnit_iff_ne_zero.mpr ha) 0
  unfold shiftMinus shiftPlus at he
  simpa only [power_pulse hk hd,sub_zero,mul_zero,zero_add] using he

theorem strict [Fact (Nat.Prime p)] (hp : 7 ≤ p) (hk : 2 ≤ k) (hd : p-1 ∣ k) :
    rb (powerMinus p k) < rb (powerPlus p k) := by
  obtain ⟨hm,hs⟩ := power_numbers (by omega : 3≤p) (by omega) hd
  omega

theorem seven : rb (powerMinus 7 6)=3 ∧ rb (powerPlus 7 6)=4 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact power_numbers (by decide) (by decide) (by decide)

theorem refutation : ¬ conjecture := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact fun h => (strict (p:=7) (k:=6) le_rfl (by decide) (by decide)).ne (h 7 6 (by decide))

theorem unbounded (M : ℕ) :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), 7 ≤ p ∧
      rb (powerMinus p (p-1))+M < rb (powerPlus p (p-1)) := by
  obtain ⟨p,hp,hh⟩ := Nat.exists_infinite_primes (4*M+7)
  have : Fact (Nat.Prime p) := ⟨hh⟩
  refine ⟨p,this,by omega,?_⟩
  obtain ⟨h1,h2⟩ := power_numbers (by omega : 3≤p) (by omega : 0<p-1) dvd_rfl
  omega

end Rainbow
