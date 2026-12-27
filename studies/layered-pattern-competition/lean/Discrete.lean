import Profiles

/-! Integer layers by exact binomial averaging. An auxiliary quadratic term
keeps the induction closed when a first layer is removed. -/
noncomputable section
namespace Layer

def fall2 (n : ℕ) : ℝ := (n : ℝ) * (n - 1 : ℝ)

def fall3 (n : ℕ) : ℝ := fall2 n * (n - 2 : ℝ)

def samePairs : List ℕ → ℝ
  | [] => 0
  | a :: k => fall2 a + samePairs k

def raw (t : ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: k => raw t k + a * samePairs k + t * fall2 a * k.sum

def density (t : ℝ) (k : List ℕ) := 3 * raw t k / fall3 k.sum

/-- Mean of a function of the two counts after repeated binary draws. -/
def toss (p q : ℝ) : ℕ → (ℕ → ℕ → ℝ) → ℝ
  | 0, f => f 0 0
  | n+1, f => toss p q n (fun i j => p * f (i+1) j + q * f i (j+1))

variable (p q : ℝ)

theorem toss_add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    toss p q n (fun i j => f i j + g i j) = toss p q n f + toss p q n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [toss,toss,toss,← ih]
    congr 1
    funext i j
    ring

theorem toss_mul (n : ℕ) (a : ℝ) (f : ℕ → ℕ → ℝ) :
    toss p q n (fun i j => a * f i j) = a * toss p q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [toss,toss,← ih]
    congr 1
    funext i j
    ring

theorem toss_const (hs : p + q = 1) (n : ℕ) (a : ℝ) :
    toss p q n (fun _ _ => a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [toss,ih,← add_mul,hs,one_mul]

theorem toss_witness (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∃ i j, i + j = n ∧ toss p q n f ≤ f i j := by
  induction n generalizing f with
  | zero => exact ⟨0,0,rfl,le_rfl⟩
  | succ n ih =>
    rw [toss]
    obtain ⟨i,j,hn,h⟩ := ih (fun i j => p * f (i+1) j + q * f i (j+1))
    rcases le_total (f (i+1) j) (f i (j+1)) with hi | hj
    · refine ⟨i,j+1,by omega,h.trans ?_⟩
      have ht := add_le_add_left (mul_le_mul_of_nonneg_left hi hp) (q * f i (j+1))
      rwa [← add_mul,hs,one_mul] at ht
    · refine ⟨i+1,j,by omega,h.trans ?_⟩
      have ht := add_le_add_right (mul_le_mul_of_nonneg_left hj hq) (p * f (i+1) j)
      rwa [← add_mul,hs,one_mul] at ht

theorem toss_first (hs : p + q = 1) (n : ℕ) :
    toss p q n (fun i _ => i) = n * p := by
  induction n with
  | zero => simp [toss]
  | succ n ih =>
    rw [toss]
    have h (i : ℕ) : p * (↑(i+1) : ℝ) + q * i = (i : ℝ) + p := by
      push_cast
      linear_combination (i : ℝ) * hs
    simp only [h,toss_add,ih,toss_const p q hs]
    push_cast
    ring

theorem toss_swap (n : ℕ) (f : ℕ → ℕ → ℝ) :
    toss p q n (fun i j => f j i) = toss q p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [toss,toss,← ih]
    congr 1
    funext i j
    ring

theorem toss_second (hs : p + q = 1) (n : ℕ) :
    toss p q n (fun _ j => j) = n * q := by
  rw [toss_swap p q n (fun i _ => i),toss_first q p ((add_comm q p).trans hs)]

theorem toss_pairs (hs : p + q = 1) (n : ℕ) :
    toss p q n (fun _ j => fall2 j) = fall2 n * q^2 := by
  induction n with
  | zero => simp [toss,fall2]
  | succ n ih =>
    rw [toss]
    have h (j : ℕ) : p * fall2 j + q * fall2 (j+1) = fall2 j + (2*q)*j := by
      unfold fall2
      push_cast
      linear_combination ((j : ℝ) * (j - 1 : ℝ)) * hs
    simp only [h,toss_add,ih,toss_mul,toss_second p q hs]
    unfold fall2
    push_cast
    ring

theorem toss_cross (hs : p + q = 1) (n : ℕ) :
    toss p q n (fun i j => (i : ℝ) * j) = fall2 n * p * q := by
  induction n with
  | zero => simp [toss,fall2]
  | succ n ih =>
    rw [toss]
    have h (i j : ℕ) :
        p * ((↑(i+1) : ℝ) * j) + q * (i * (↑(j+1) : ℝ)) = (i : ℝ) * j + p * j + q * i := by
      push_cast
      linear_combination ((i : ℝ) * j) * hs
    simp only [h,toss_add,ih,toss_mul,toss_first p q hs,toss_second p q hs]
    unfold fall2
    push_cast
    ring

theorem toss_triples (hs : p + q = 1) (n : ℕ) :
    toss p q n (fun _ j => fall3 j) = fall3 n * q^3 := by
  induction n with
  | zero => simp [toss,fall3,fall2]
  | succ n ih =>
    rw [toss]
    have h (j : ℕ) : p * fall3 j + q * fall3 (j+1) = fall3 j + (3*q)*fall2 j := by
      unfold fall3 fall2
      push_cast
      linear_combination ((j : ℝ) * (j - 1 : ℝ) * (j - 2 : ℝ)) * hs
    simp only [h,toss_add,ih,toss_mul,toss_pairs p q hs]
    unfold fall3 fall2
    push_cast
    ring

theorem toss_mixed (hs : p + q = 1) (n : ℕ) :
    toss p q n (fun i j => i * fall2 j) = fall3 n * p * q^2 := by
  induction n with
  | zero => simp [toss,fall3,fall2]
  | succ n ih =>
    rw [toss]
    have h (i j : ℕ) : p * (↑(i+1) * fall2 j) + q * (i * fall2 (j+1)) =
        i * fall2 j + p * fall2 j + (2*q)*((i : ℝ) * j) := by
      unfold fall2
      push_cast
      linear_combination ((i : ℝ) * j * (j - 1 : ℝ)) * hs
    simp only [h,toss_add,ih,toss_mul,toss_pairs p q hs,toss_cross p q hs]
    unfold fall3 fall2
    push_cast
    ring

def tilt (t A B β : ℝ) (i j : ℕ) : ℝ :=
  A * fall3 j + (β * B) * fall2 j + B * (i * fall2 j) + t * (j * fall2 i) + β * fall2 i

theorem toss_tilt (hs : p + q = 1) (t A B β : ℝ) (n : ℕ) :
    toss p q n (tilt t A B β) =
      fall3 n * (q^3 * A + p * q^2 * B + t * p^2 * q) +
      β * fall2 n * (p^2 + q^2 * B) := by
  have hs' := (add_comm q p).trans hs
  have hp : toss p q n (fun i _ => fall2 i) = fall2 n * p^2 := by
    rw [toss_swap p q n (fun _ i => fall2 i),toss_pairs q p hs']
  have hm : toss p q n (fun i j => j * fall2 i) = fall3 n * q * p^2 := by
    rw [toss_swap p q n (fun j i => j * fall2 i),toss_mixed q p hs']
  unfold tilt
  simp only [toss_add,toss_mul,toss_triples p q hs,toss_pairs p q hs,toss_mixed p q hs,hp,hm]
  ring

/-- A multinomial lower bound. The parameter β carries the contribution of
all earlier layers to the repeated pair in a later one. -/
theorem tilted_round (t : ℝ) (l : List ℝ) (hl : Good l) (hL : 0 < l.sum)
    (n : ℕ) (β : ℝ) :
    ∃ k : List ℕ, k.length = l.length ∧ k.sum = n ∧
      fall3 n * (value t l / l.sum^3) + β * fall2 n * (sq l / l.sum^2) ≤
      raw t k + β * samePairs k := by
  induction l generalizing n β with
  | nil => simp at hL
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hl
    rw [List.sum_cons] at hL ⊢
    rcases (mass_nn hl).eq_or_lt with h | h
    · have hem : l = [] := by
        by_contra he
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l he
        have hm := List.single_le_sum (fun y hy => (hl y hy).le) x hx
        exact (hl x hx).not_ge (hm.trans h.ge)
      subst l
      refine ⟨[n],rfl,by simp,?_⟩
      simp [sq,value,raw,samePairs,ha.ne']
    have hp := div_nonneg ha.le hL.le
    have hq := div_nonneg h.le hL.le
    have hs : a / (a + l.sum) + l.sum / (a + l.sum) = 1 := by
      rw [← add_div,div_self hL.ne']
    obtain ⟨i,j,hij,h₀⟩ := toss_witness _ _ hp hq hs n
      (tilt t (value t l / l.sum^3) (sq l / l.sum^2) β)
    rw [toss_tilt _ _ hs] at h₀
    obtain ⟨k,hk,hm,hv⟩ := ih hl h j (β + i)
    refine ⟨i :: k,by simp [hk],by simp [hm,hij],?_⟩
    rw [value,sq,raw,samePairs,hm]
    refine le_trans (le_of_eq ?_) (h₀.trans ?_)
    · field_simp
    · unfold tilt
      linarith

theorem fall3_pos {n : ℕ} (hn : 3 ≤ n) : 0 < fall3 n := by
  have ht : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- For every prescribed order the ordinary layered density can already
match or beat the Price polynomial at the original real profile. -/
theorem discrete_lower (t : ℝ) {l : List ℝ} (hl : Feasible l) (n : ℕ) (hn : 3 ≤ n) :
    ∃ k : List ℕ, k.length = l.length ∧ k.sum = n ∧ 3 * value t l ≤ density t k := by
  obtain ⟨k,hk,hm,h⟩ := tilted_round t l hl.1 (by rw [hl.2]; norm_num) n 0
  simp only [hl.2,one_pow,div_one,zero_mul,add_zero] at h
  refine ⟨k,hk,hm,?_⟩
  rw [density,hm,le_div_iff₀ (fall3_pos hn)]
  linarith

theorem discrete_approx (t : ℝ) {l : List ℝ} (hl : Feasible l)
    {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ k : List ℕ, max 3 N ≤ k.sum ∧ 3 * value t l - ε ≤ density t k := by
  obtain ⟨k,_,hm,hv⟩ := discrete_lower t hl (max 3 N) (le_max_left _ _)
  exact ⟨k,hm.ge,(sub_le_self _ he.le).trans hv⟩

def crossPairs : List ℕ → ℝ
  | [] => 0
  | a :: k => crossPairs k + a * (k.sum : ℝ)

theorem crossPairs_nn (k : List ℕ) : 0 ≤ crossPairs k := by
  induction k with
  | nil => exact le_rfl
  | cons a k ih => exact add_nonneg ih (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem crossPairs_eq (k : List ℕ) :
    2 * crossPairs k + samePairs k + (k.sum : ℝ) = (k.sum : ℝ)^2 := by
  induction k with
  | nil => simp [crossPairs,samePairs]
  | cons a k ih =>
    rw [crossPairs,samePairs,fall2,List.sum_cons,Nat.cast_add]
    linear_combination ih

def scaled (m : ℝ) (k : List ℕ) := k.map fun i : ℕ => (i : ℝ) / m

theorem scaled_profile (t m : ℝ) (hm : 0 < m) (k : List ℕ) :
    m * (scaled m k).sum = k.sum ∧ m^2 * sq (scaled m k) = samePairs k + k.sum ∧
    m^3 * value t (scaled m k) = raw t k + (1 + t) * crossPairs k := by
  induction k with
  | nil => simp [scaled,value,sq,raw,samePairs,crossPairs]
  | cons a k ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have hs : scaled m (a :: k) = (a : ℝ) / m :: scaled m k := rfl
    rw [hs,List.sum_cons,List.sum_cons,Nat.cast_add,sq,value,raw,samePairs,crossPairs,fall2]
    refine ⟨?_,?_,?_⟩
    · rw [mul_add,h₁,mul_div_cancel₀ _ hm.ne']
    · rw [mul_add,h₂,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hm.ne')]
      ring
    · rw [mul_add,mul_add,h₃]
      have hs₁ := congrArg (fun z => t * (a : ℝ)^2 * z) h₁
      have hs₂ := congrArg (fun z => (a : ℝ) * z) h₂
      field_simp
      linear_combination hs₁ + hs₂

/-- Exact finite correction after normalizing and discarding empty layers. -/
theorem discrete_identity (t : ℝ) (k : List ℕ) (hn : 3 ≤ k.sum) :
    ∃ l, Feasible l ∧ l.length ≤ k.length ∧
      (k.sum : ℝ)^3 * value t l = raw t k + (1+t) * crossPairs k ∧
      (k.sum : ℝ)^2 * (1 - sq l) = 2 * crossPairs k := by
  have h : 0 < (k.sum : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := scaled_profile t _ h k
  have hs (a : ℝ) (ha : a ∈ scaled k.sum k) : 0 ≤ a := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact div_nonneg (Nat.cast_nonneg _) h.le
  obtain ⟨l,hl,hln,hm,hq,hv⟩ := prune t _ hs
  refine ⟨l,⟨hl,hm.trans ?_⟩,by simpa [scaled] using hln,by rw [hv,h₃],?_⟩
  · exact mul_left_cancel₀ h.ne' (h₁.trans (mul_one _).symm)
  · rw [hq]
    linear_combination -h₂ - crossPairs_eq k

theorem discrete_upper (t : ℝ) (ht : 0 ≤ t) (k : List ℕ) (hn : 3 ≤ k.sum) :
    ∃ l, Feasible l ∧ l.length ≤ k.length ∧
      density t k ≤ 3 * value t l * (k.sum : ℝ)^2 /
        ((k.sum - 1 : ℝ) * (k.sum - 2 : ℝ)) := by
  obtain ⟨l,hl,hlen,h₁,_⟩ := discrete_identity t k hn
  have ht' := mul_nonneg (add_nonneg zero_le_one ht) (crossPairs_nn k)
  have h : 0 < (k.sum : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨l,hl,hlen,?_⟩
  unfold density
  refine le_trans (div_le_div_of_nonneg_right (b := 3 * ((k.sum : ℝ)^3 * value t l))
    (by rw [h₁]; linarith) (fall3_pos hn).le) (le_of_eq ?_)
  rw [fall3,fall2,mul_assoc (k.sum : ℝ)]
  rw [show 3 * ((k.sum : ℝ)^3 * value t l) =
    (k.sum : ℝ) * (3 * value t l * (k.sum : ℝ)^2) by ring]
  exact mul_div_mul_left _ _ h.ne'

end Layer
