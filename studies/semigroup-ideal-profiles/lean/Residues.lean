import Balance
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sigma

namespace IdealWidth

def Numerical (d : ℕ) (S : Set ℕ) :=
  0 ∈ S ∧ d+1 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) ∧
    (∀ a ∈ S, 0 < a → d+1 ≤ a) ∧ ∃ C, ∀ n : ℕ, C ≤ n → n ∈ S

def Normal (S I : Set ℕ) := 0 ∈ I ∧ ∀ a ∈ I, ∀ b ∈ S, a+b ∈ I

def TailClosed (d : ℕ) (I : Set ℕ) :=
  0 ∈ I ∧ (∀ a ∈ I, a+(d+1) ∈ I) ∧ ∃ C, ∀ n : ℕ, C ≤ n → n ∈ I

noncomputable def genus (S : Set ℕ) := (Sᶜ : Set ℕ).ncard

variable {d : ℕ} {S I J : Set ℕ} {i j : Fin d} {a b n : ℕ}

theorem contains (hi : Normal S I) : S ⊆ I := by
  intro n hn
  simpa using hi.2 _ hi.1 _ hn

theorem self_normal (hs : Numerical d S) : Normal S S := ⟨hs.1,hs.2.2.1⟩

theorem closed (hs : Numerical d S) (hi : Normal S I) : TailClosed d I := by
  obtain ⟨C,hc⟩ := hs.2.2.2.2
  exact ⟨hi.1,fun a ha => hi.2 a ha _ hs.2.1,C,fun n hn => contains hi (hc n hn)⟩

def code (i : Fin d) (a : ℕ) := (d+1)*a + (i.val+1)

theorem code_mod (i : Fin d) (a : ℕ) : code i a % (d+1) = i.val+1 := by
  rw [code,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem code_inj (he : code i a = code j b) : i = j ∧ a = b := by
  have ht := congrArg (· % (d+1)) he
  rw [code_mod,code_mod] at ht
  have hi : i = j := Fin.ext (by omega)
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0 < d+1) (Nat.add_right_cancel he)⟩

theorem decompose (d n : ℕ) : (d+1) ∣ n ∨ ∃ i : Fin d, ∃ a, code i a = n := by
  by_cases h : n % (d+1) = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  · have := Nat.mod_lt n (by omega : 0 < d+1)
    have := Nat.mod_add_div n (d+1)
    exact Or.inr ⟨⟨n%(d+1)-1,by omega⟩,n/(d+1),by simp only [code]; omega⟩

theorem code_succ (i : Fin d) (a : ℕ) : code i (a+1) = code i a + (d+1) := by
  rw [code,code,Nat.mul_succ]
  omega

theorem code_large (i : Fin d) (a : ℕ) : a ≤ code i a := by
  have := Nat.mul_le_mul_right a (by omega : 1 ≤ d+1)
  rw [one_mul] at this
  unfold code
  omega

theorem multiple_mem (h : TailClosed d I) (hd : (d+1) ∣ n) : n ∈ I := by
  obtain ⟨a,rfl⟩ := hd
  induction a with
  | zero => simpa using h.1
  | succ a ih => rw [Nat.mul_succ]; exact h.2.1 _ ih

open scoped Classical
theorem exists_code (hi : TailClosed d I) (i : Fin d) : ∃ a, code i a ∈ I := by
  obtain ⟨C,hc⟩ := hi.2.2
  exact ⟨C,hc _ (code_large i C)⟩

noncomputable def coords (d : ℕ) (I : Set ℕ) (i : Fin d) :=
  if h : ∃ a, code i a ∈ I then Nat.find h else 0

theorem at_coord (hi : TailClosed d I) (i : Fin d) : code i (coords d I i) ∈ I := by
  rw [coords,dite_eq_left (exists_code hi i)]
  exact Nat.find_spec (exists_code hi i)

theorem mem_code (hi : TailClosed d I) : code i a ∈ I ↔ coords d I i ≤ a := by
  constructor
  · intro h
    rw [coords,dite_eq_left (exists_code hi i)]
    exact Nat.find_min' _ h
  · intro h
    induction h with
    | refl => exact at_coord hi i
    | step _ ih => rw [code_succ]; exact hi.2.1 _ ih

theorem inclusion (hi : TailClosed d I) (hj : TailClosed d J) :
    I ⊆ J ↔ coords d J ≤ coords d I := by
  constructor
  · intro h i
    exact (mem_code hj).mp (h (at_coord hi i))
  · intro h n hn
    rcases decompose d n with hm | ⟨i,a,rfl⟩
    · exact multiple_mem hj hm
    · exact (mem_code hj).mpr ((h i).trans ((mem_code hi).mp hn))

theorem coord_inj (hi : TailClosed d I) (hj : TailClosed d J)
    (he : coords d I = coords d J) : I = J :=
  Set.Subset.antisymm ((inclusion hi hj).mpr he.ge) ((inclusion hj hi).mpr he.le)

theorem positive_coords (hs : Numerical d S) (i : Fin d) : 0 < coords d S i := by
  by_contra! hn
  have ht := at_coord (closed hs (self_normal hs)) i
  rw [Nat.eq_zero_of_le_zero hn,code,mul_zero,zero_add] at ht
  have := hs.2.2.2.1 _ ht (by omega)
  omega

end IdealWidth
