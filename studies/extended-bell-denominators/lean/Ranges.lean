import Sixdeniers

noncomputable section
namespace ExtendedBell
open Finset

variable {K L : Params} {n : ℕ}
variable {f g : ℕ → ℚ}

theorem Q_step (K : Params) (n : ℕ) : Q K n * Q K 1 ≤ Q K (n+1) := by
  induction K using Multiset.induction_on with
  | empty => simp [Q_empty]
  | cons a K ih =>
    rw [one_cons,Q_cons,Q_cons,mul_mul_mul_comm,Nat.ascFactorial_succ,
      mul_comm ((a+1).ascFactorial n)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) ih

theorem B_grows (K : Params) (hn : 0 < n) : B K n < B K (n+1) := by
  have w : 1 ≤ ker K n 1 := by
    have := Q_pos K n
    have := Q_pos K 1
    rw [ker,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Q_step K n
  have t : B K n ≤ ker K n 1 * B K n :=
    le_mul_of_one_le_left (B_pos K n).le w
  rw [recursion,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,zero_add]
  apply t.trans_lt
  refine lt_add_of_pos_left _ (sum_pos ?_ (nonempty_range_iff.mpr hn.ne'))
  intro i hi
  have := Nat.choose_pos (mem_range.mp hi).le
  have := B_pos K i
  have := ker_pos K i (n-i+1)
  positivity

theorem corrected_grows (K : Params) (hn : 0 < n) : corrected K n < corrected K (n+1) := by
  have t : universal K.sum n ≤ universal K.sum (n+1) := by
    apply Nat.le_of_dvd (box_pos _ _)
    exact (dvd_mul_right _ _).trans (boxed _ _ _)
  have h : 0 < (universal K.sum n:ℚ) := by exact_mod_cast box_pos (K.sum+1) n
  exact (mul_lt_mul_of_pos_left (B_grows K hn) h).trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast t) (B_pos _ _).le)

theorem corrected_zero (K : Params) : corrected K 0 = 1 := by
  simp [corrected,universal,box_zero,initial]

/-- Once a starting index is specified, the range determines the increasing tail. -/
theorem tail_unique (h : Set.range f = Set.range g)
    {a b : ℕ} (hf : StrictMono (fun i => f (i+a))) (hg : StrictMono (fun i => g (i+b)))
    (uf : ∀ i, i < a → f i = 1) (ug : ∀ i, i < b → g i = 1)
    (vf : 1 < f a) (vg : 1 < g b) :
    ∀ i, f (i+a) = g (i+b) := by
  have aux : ∀ {p q : ℕ → ℚ} {u v : ℕ}, Set.range p = Set.range q →
      StrictMono (fun i => p (i+u)) → StrictMono (fun i => q (i+v)) →
      (∀ i, i < v → q i = 1) → 1 < p u → ∀ i, (∀ j < i, p (j+u) = q (j+v)) →
      q (i+v) ≤ p (i+u) := by
    intro p q u v e hp hq uq vp i ih
    have l : 1 < p (i+u) := vp.trans_le (by simpa using hp.monotone (Nat.zero_le i))
    obtain ⟨k,r⟩ : p (i+u) ∈ Set.range q := e ▸ Set.mem_range_self _
    have kv : v ≤ k := by
      by_contra! a'
      rw [uq k a'] at r
      exact l.ne r
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' kv
    have t : i ≤ j := by
      by_contra! t
      exact (hp t).ne ((ih j t).trans r)
    exact (hq.monotone t).trans_eq r
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    exact le_antisymm (aux h.symm hg hf uf vg i (fun j hj => (ih j hj).symm))
      (aux h hf hg ug vf i ih)

def Begins (f : ℕ → ℚ) (a : ℕ) : Prop :=
  StrictMono (fun i => f (i+a)) ∧ (∀ i, i < a → f i = 1) ∧ 1 < f a

theorem Begins.tail {a b : ℕ} (u : Begins f a) (v : Begins g b) (h : Set.range f = Set.range g) :
    ∀ i, f (i+a) = g (i+b) :=
  tail_unique h u.1 v.1 u.2.1 v.2.1 u.2.2 v.2.2

theorem Begins.eq {a : ℕ} (u : Begins f a) (v : Begins g a) (h : Set.range f = Set.range g) :
    f = g := by
  funext i
  by_cases w : i < a
  · rw [u.2.1 _ w,v.2.1 _ w]
  simpa [Nat.sub_add_cancel (le_of_not_gt w)] using u.tail v h (i-a)

theorem begins_two (z : f 0 = 1) (o : f 1 = 1) (h : ∀ i, 0 < i → f i < f (i+1)) :
    Begins f 2 := by
  refine ⟨strictMono_nat_of_lt_succ (fun i => ?_),?_,o.symm.trans_lt (h 1 (by decide))⟩
  · exact h (i+2) (by omega)
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> assumption

theorem B_begins (K : Params) : Begins (B K) 2 :=
  begins_two (initial K) (first K) (fun _ => B_grows K)

theorem corrected_two (h : K.sum = 0) : Begins (corrected K) 2 :=
  begins_two (corrected_zero K) (by rw [corrected_first,h]; norm_num)
    (fun _ => corrected_grows K)

theorem corrected_one (h : K.sum ≠ 0) : Begins (corrected K) 1 := by
  refine ⟨strictMono_nat_of_lt_succ (fun i => corrected_grows K (n:=i+1) (by omega)),?_,?_⟩
  · intro i hi
    rw [show i=0 by omega,corrected_zero]
  rw [corrected_first]
  exact_mod_cast (show 1 < (K.sum+1).factorial from
    (Nat.factorial_lt (show 0 < 1 by decide)).mpr (by omega))

theorem distinct_range : Function.Injective (fun K => Set.range (B K)) :=
  fun K L h => distinct ((B_begins K).eq (B_begins L) h)

theorem corrected_one_even (h : L.sum ≠ 0) : ∃ m : ℕ, corrected L 1 = 2*(m:ℚ) := by
  obtain ⟨m,e⟩ := Nat.dvd_factorial (show 0 < 2 by decide) (show 2 ≤ L.sum+1 by omega)
  exact ⟨m,by rw [corrected_first,e]; push_cast; rfl⟩

theorem corrected_two_even (L : Params) : ∃ m : ℕ, corrected L 2 = 2*(m:ℚ) := by
  obtain ⟨m,e⟩ := uniform (K:=L) (le_refl L.sum) 2
  dsimp only at e
  have t : 2 ∣ (L.sum+1).ascFactorial 2 := by
    rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ,Nat.ascFactorial_zero,mul_one,add_zero]
    rcases show 2 ∣ L.sum+1 ∨ 2 ∣ L.sum+1+1 by omega with a|a
    · exact dvd_mul_of_dvd_right a _
    exact dvd_mul_of_dvd_left a _
  obtain ⟨r,v⟩ := t
  refine ⟨r*m,?_⟩
  rw [corrected,universal,box_succ,v,Nat.cast_mul,Nat.cast_mul,mul_assoc,e]
  push_cast
  ring

theorem blocks_separated (u : blocks K) (v : L.sum ≠ 0) :
    Set.range (B K) ≠ Set.range (corrected L) := by
  intro e
  have t := (B_begins K).tail (corrected_one v) e
  have a : B K 2 = corrected L 1 := t 0
  have b : B K 3 = corrected L 2 := t 1
  obtain ⟨m,hm⟩ := corrected_one_even v
  obtain ⟨n,hn⟩ := corrected_two_even L
  obtain ⟨r,hr⟩ := u.factorial 1 2
  have k : ker K 1 2 = (r:ℚ) := by
    have := Q_pos K 1
    have := Q_pos K 2
    rw [ker,hr,Nat.cast_mul,Nat.cast_mul]
    field_simp
  rw [third,k,a,hm,hn] at b
  have : 1 + 2*r + r*(2*m) = 2*n := by exact_mod_cast b
  rw [show r*(2*m)=2*(r*m) by ring] at this
  omega

theorem preserved_range : Function.Injective (fun K => Set.range (preserved K)) := by
  intro K L e
  change Set.range (preserved K) = Set.range (preserved L) at e
  have aux : ∀ {M : Params}, ¬blocks M → M.sum ≠ 0 := by
    intro M h t
    have w := Multiset.eq_replicate_card.mpr (Multiset.sum_eq_zero_iff.mp t)
    exact h (w.symm ▸ blocks.ones _)
  unfold preserved at e
  split_ifs at e with h u u
  · exact distinct_range e
  · exact False.elim (blocks_separated h (aux u) e)
  · exact False.elim (blocks_separated u (aux h) e.symm)
  exact corrected_distinct ((corrected_one (aux h)).eq (corrected_one (aux u)) e)

theorem zero_weight_second (r : ℕ) :
    corrected (Multiset.replicate r 0) 2 = 2 * (1+(2:ℚ)^r) := by
  have t : Q (Multiset.replicate r 0) 1 = 1 := by simp [Q]
  rw [corrected,second_formula,t,universal]
  norm_num [rise,box_prod,Nat.ascFactorial_succ]

theorem factorial_match {w r : ℕ} (v : w ≠ 0)
    (e : 2 * (1+2^r) = (w+1).factorial) : w = 2 ∧ r = 1 := by
  have p : 1 ≤ 2^r := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have q : w ≠ 1 := by
    rintro rfl
    norm_num [Nat.factorial] at e
  have u : r ≠ 0 := by
    rintro rfl
    have t := Nat.factorial_le (show 3 ≤ w+1 by omega)
    norm_num [Nat.factorial] at t e
    omega
  have a : w = 2 := by
    by_contra z
    have t := Nat.dvd_factorial (show 0 < 4 by decide) (show 4 ≤ w+1 by omega)
    have s : 2 ∣ 2^r := dvd_pow_self 2 u
    omega
  subst w
  have y : 2^r = 2 := by norm_num [Nat.factorial] at e; omega
  refine ⟨rfl,?_⟩
  by_contra z
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ r by omega)
  omega

theorem corrected_separated (u : K.sum = 0) (v : L.sum ≠ 0) :
    Set.range (corrected K) ≠ Set.range (corrected L) := by
  intro e
  have t := (corrected_two u).tail (corrected_one v) e
  have a : corrected K 2 = corrected L 1 := t 0
  have b : corrected K 3 = corrected L 2 := t 1
  have o := Multiset.eq_replicate_card.mpr (Multiset.sum_eq_zero_iff.mp u)
  rw [o,zero_weight_second,corrected_first] at a
  obtain ⟨c,d⟩ := factorial_match v (r:=K.card) (by exact_mod_cast a)
  have low : 1 < B L 2 := (first L).symm.trans_lt (B_grows L (n:=1) (by decide))
  rw [o,d,corrected,corrected,universal,universal,c,third,second] at b
  norm_num [ker,Q,box_prod,prod_range_succ,Nat.ascFactorial_succ] at b
  linarith

theorem corrected_range : Function.Injective (fun K => Set.range (corrected K)) := by
  intro K L e
  by_cases u : K.sum = 0
  · by_cases v : L.sum = 0
    · exact corrected_distinct ((corrected_two u).eq (corrected_two v) e)
    exact False.elim (corrected_separated u v e)
  by_cases v : L.sum = 0
  · exact False.elim (corrected_separated v u e.symm)
  exact corrected_distinct ((corrected_one u).eq (corrected_one v) e)

theorem adaptation_range : ∃ S : ℕ → ℕ → ℕ, (∀ w n, 0 < S w n) ∧
    (∀ K : Params, Whole (fun n => S K.sum n * B K n)) ∧
    Function.Injective (fun K : Params => Set.range (fun n => (S K.sum n:ℚ) * B K n)) :=
  ⟨universal,fun _ _ => box_pos _ _,corrected_integral,corrected_range⟩

end ExtendedBell
