import Coverage

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


inductive Legal : List Bool → Prop
  | empty : Legal []
  | low {w} : Legal w → Legal (false::w)
  | high {w} : Legal w → Legal (true::false::w)
  | last : Legal [true]

def Starts (x : ℝ) : List Bool → Prop
  | [] => True
  | b::w => digit x=b ∧ Starts (shift x) w

def value (q : ℝ) : List Bool → ℝ
  | [] => 0
  | b::w => q*((if b then 1 else 0)+value q w)

def L := value τ
def S := value (-φ)

/-- Include the forced zero following a terminal one. -/
def width : List Bool → ℕ
  | [] => 0
  | [true] => 2
  | _::w => width w+1

variable {w : List Bool}

theorem width_low (w : List Bool) : width (false::w)=width w+1 := by cases w <;> rfl

theorem width_high (w : List Bool) : width (true::false::w)=width w+2 := by
  rw [width,width_low];simp

theorem value_twin (w : List Bool) : Twin (L w) (S w) := by
  induction w with
  | nil => exact Twin.zero
  | cons b w ih =>
    cases b
    · exact Twin.tau.mul (Twin.zero.add ih)
    exact Twin.tau.mul (Twin.one.add ih)

theorem low_bit : digit x = false ↔ x<τ := by simp [digit]
theorem high_bit : digit x = true ↔ τ≤x := by simp [digit]

theorem legal_of_starts {x : ℝ} {w : List Bool} (hx : 0≤x) (hu : x<1) (h : Starts x w) : Legal w := by
  match w with
  | [] => exact .empty
  | false::w =>
    obtain ⟨h1,h2⟩ := shift_bounds hx hu
    exact .low (legal_of_starts h1 h2 h.2)
  | [true] => exact .last
  | true::false::w =>
    obtain ⟨h1,h2⟩ := shift_bounds hx hu
    obtain ⟨h3,h4⟩ := shift_bounds h1 h2
    exact .high (legal_of_starts h3 h4 h.2.2)
  | true::true::w =>
    exact ((shift_forced (high_bit.mp h.1) hu).not_ge (high_bit.mp h.2.1)).elim

theorem low_inv (ht : 0≤t) (hu : t<1) :
    0≤τ*t ∧ τ*t<1 ∧ digit (τ*t)=false ∧ shift (τ*t)=t := by
  have hh : τ*t<τ := by nlinarith [tau_pos]
  exact ⟨mul_nonneg tau_pos.le ht,hh.trans tau_lt,low_bit.mpr hh,
    by rw [shift_low hh,← mul_assoc,phi_tau,one_mul]⟩

theorem high_inv (ht : 0≤t) (hu : t<1) :
    0≤τ+τ^2*t ∧ τ+τ^2*t<1 ∧ digit (τ+τ^2*t)=true ∧
    digit (shift (τ+τ^2*t))=false ∧ shift (shift (τ+τ^2*t))=t := by
  have hh : τ ≤ τ+τ^2*t := by linarith [mul_nonneg (sq_nonneg τ) ht]
  have he : shift (τ+τ^2*t)=τ*t := by
    rw [shift_high hh]
    linear_combination (1+τ*t)*phi_tau
  obtain ⟨_,_,ha,hb⟩ := low_inv ht hu
  exact ⟨tau_pos.le.trans hh,
    by nlinarith [tau_sq,mul_lt_mul_of_pos_left hu (sq_pos_of_pos tau_pos)],
    high_bit.mpr hh,by rw [he,ha],by rw [he,hb]⟩

theorem low_back (h : digit x=false) : x=τ*shift x := by
  rw [shift_low (low_bit.mp h),← mul_assoc,tau_phi,one_mul]

theorem high_back (h : digit x=true) (hu : x<1) : x=τ+τ^2*shift (shift x) := by
  have hi := high_bit.mp h
  rw [shift_low (shift_forced hi hu),shift_high hi]
  have he : τ^2*φ=τ := by linear_combination τ*tau_phi
  rw [← mul_assoc,he,mul_sub,← mul_assoc,tau_phi];ring

def place (w : List Bool) (t : ℝ) := L w + τ^width w*t
def mate (w : List Bool) (u : ℝ) := S w + (-φ)^width w*u

theorem place_low (w : List Bool) (t : ℝ) : place (false::w) t=τ*place w t := by
  simp [place,L,width_low,value,pow_succ];ring

theorem place_high (w : List Bool) (t : ℝ) :
    place (true::false::w) t=τ+τ^2*place w t := by
  simp only [place,L,width_high,value,pow_add,ite_true,Bool.false_eq_true,ite_false];ring

theorem place_last (t : ℝ) : place [true] t=τ+τ^2*t := by
  simp [place,L,width,value]

theorem cylinder (h : Legal w) :
    (0≤x ∧ x<1 ∧ Starts x w) ↔ ∃ t, 0≤t ∧ t<1 ∧ x=place w t := by
  induction h generalizing x with
  | empty =>
    have he (t : ℝ) : place [] t=t := by simp [place,L,value,width]
    simp [Starts,he]
  | low h ih =>
    constructor
    · rintro ⟨hx,hu,hb,hs⟩
      obtain ⟨h1,h2⟩ := shift_bounds hx hu
      obtain ⟨t,ht,h3,he⟩ := ih.mp ⟨h1,h2,hs⟩
      exact ⟨t,ht,h3,by rw [place_low,← he];exact low_back hb⟩
    rintro ⟨t,ht,h3,rfl⟩
    rw [place_low]
    obtain ⟨h1,h2,hs⟩ := ih.mpr ⟨t,ht,h3,rfl⟩
    obtain ⟨hx,hu,hb,he⟩ := low_inv h1 h2
    exact ⟨hx,hu,hb,he.symm ▸ hs⟩
  | high h ih =>
    constructor
    · rintro ⟨hx,hu,hb,_,hs⟩
      obtain ⟨h1,h2⟩ := shift_bounds hx hu
      obtain ⟨h3,h4⟩ := shift_bounds h1 h2
      obtain ⟨t,ht,h5,he⟩ := ih.mp ⟨h3,h4,hs⟩
      exact ⟨t,ht,h5,by rw [place_high,← he];exact high_back hb hu⟩
    rintro ⟨t,ht,h3,rfl⟩
    rw [place_high]
    obtain ⟨h1,h2,hs⟩ := ih.mpr ⟨t,ht,h3,rfl⟩
    obtain ⟨hx,hu,hb,hc,he⟩ := high_inv h1 h2
    exact ⟨hx,hu,hb,hc,he.symm ▸ hs⟩
  | last =>
    constructor
    · rintro ⟨hx,hu,hb,_⟩
      obtain ⟨h1,h2⟩ := shift_bounds hx hu
      obtain ⟨h3,h4⟩ := shift_bounds h1 h2
      exact ⟨_,h3,h4,by rw [place_last];exact high_back hb hu⟩
    rintro ⟨t,ht,h3,rfl⟩
    rw [place_last]
    obtain ⟨hx,hu,hb,_⟩ := high_inv ht h3
    exact ⟨hx,hu,hb,trivial⟩

end Phi
