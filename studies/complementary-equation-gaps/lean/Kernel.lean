import Affine

namespace Complementary

/-- A one-digit selection multiplies the slope by M and adds a fixed Boolean mask. -/
def Jump (p M : ℕ) (mask : Bool) : Prop :=
  ∀ a b : ℕ, a%3 ≠ 0 → ∃ r c : ℕ, r < p ∧
    ∀ n, bit (a*(p*n+r)+b) = (mask ^^ bit (M*a*n+c))

theorem product_unit {a b : ℕ} (ha : a%3 ≠ 0) (hb : b%3 ≠ 0) : (a*b)%3 ≠ 0 := by
  rw [Nat.mul_mod]
  have h : a%3 < 3 := Nat.mod_lt _ (by decide)
  have k : b%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases a%3 <;> interval_cases b%3 <;> omega

theorem jump_exists (p : ℕ) (hp : 0 < p) :
    ∃ M mask, M%3 ≠ 0 ∧ 0 < M ∧ (1 < p → 1 < M) ∧ Jump p M mask := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases h : p%3=0
    · let z := p/3
      have hz : p=3*z := by unfold z; omega
      obtain ⟨M,mask,hu,hm,_,g⟩ := ih z (by omega) (by omega)
      refine ⟨M*2,!mask,product_unit hu (by decide),by omega,by omega,?_⟩
      intro a b ha
      obtain ⟨r,hr,e⟩ := digit_select a b ha 2 (by decide)
      obtain ⟨s,c,hs,w⟩ := g (2*a) (2*((a*r+b)/3)+1) (by omega)
      refine ⟨3*s+r,c,by omega,?_⟩
      intro n
      rw [show p*n+(3*s+r)=3*(z*n+s)+r by rw [hz]; ring,
        next_two _ _ _ _ e,w, Nat.mul_assoc M 2 a]
      cases mask <;> simp
    refine ⟨p,false,h,hp,fun t => t,?_⟩
    intro a b _
    refine ⟨0,b,hp,fun n => ?_⟩
    rw [show a*(p*n+0)+b=p*a*n+b by ring]
    simp

def kernel (p : ℕ) (f : ℕ → Bool) : Set (ℕ → Bool) :=
  {g | ∃ e r : ℕ, r < p^e ∧ ∀ n, g n = f (p^e*n+r)}

theorem kernel_step {p : ℕ} {f : ℕ → Bool} (h : f ∈ kernel p bit) {r : ℕ} (hr : r < p) :
    (fun n => f (p*n+r)) ∈ kernel p bit := by
  obtain ⟨e,s,hs,h⟩ := h
  refine ⟨e+1,p^e*r+s,?_,fun n => ?_⟩
  · rw [pow_succ]
    have g := Nat.mul_le_mul_left (p^e) (show r+1 ≤ p from hr)
    rw [Nat.mul_add,Nat.mul_one] at g
    omega
  dsimp
  rw [h,pow_succ]
  congr 1
  ring

theorem kernel_double {p M a b : ℕ} {mask : Bool} (h : Jump p M mask)
    (hu : M%3 ≠ 0) (ha : a%3 ≠ 0) (f : traceAt a b ∈ kernel p bit) :
    ∃ d, traceAt (M^2*a) d ∈ kernel p bit := by
  obtain ⟨r,c,hr,u⟩ := h a b ha
  obtain ⟨s,d,hs,v⟩ := h (M*a) c (product_unit hu ha)
  refine ⟨d,?_⟩
  have g := kernel_step (kernel_step f hr) hs
  have eq : (fun n => traceAt a b (p*(p*n+s)+r)) = traceAt (M^2*a) d := by
    funext n
    unfold traceAt
    rw [u,v,← Bool.xor_assoc,Bool.xor_self,sq,Nat.mul_assoc M M a]
    simp
  rw [← eq]
  exact g

theorem unit_power {M : ℕ} (hu : M%3 ≠ 0) (e : ℕ) : (M^e)%3 ≠ 0 := by
  induction e with
  | zero => rw [pow_zero]; decide
  | succ e ih =>
    rw [pow_succ]
    exact product_unit ih hu

theorem kernel_infinite (p : ℕ) (hp : 2 ≤ p) : (kernel p bit).Infinite := by
  obtain ⟨M,mask,hu,_,hm,jump⟩ := jump_exists p (by omega)
  have step (e : ℕ) : ∃ d, traceAt (M^(2*e)) d ∈ kernel p bit := by
    induction e with
    | zero =>
      refine ⟨0,0,0,by simp,fun n => ?_⟩
      simp [traceAt]
    | succ e ih =>
      obtain ⟨b,f⟩ := ih
      rw [show 2*(e+1)=2+2*e by omega,pow_add]
      exact kernel_double jump hu (unit_power hu _) f
  choose d hd using step
  let F := fun n => traceAt (M^(2*n)) (d n)
  have inj : Function.Injective F := by
    intro i j eq
    have u := (affine_rigidity (unit_power hu (2*i)) (unit_power hu (2*j)) eq).1
    have w := hm hp
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((Nat.pow_lt_pow_right w (show 2*i<2*j by omega)).ne u)
    · rfl
    exact False.elim ((Nat.pow_lt_pow_right w (show 2*j<2*i by omega)).ne u.symm)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact hd i

end Complementary
