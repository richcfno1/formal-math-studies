import Products.Words
import Products.Target

namespace Products
variable {w : Word Four}

/-- If a periodic factor crosses i cuts and has length greater than i*p+r,
    the window at cyclic offset r occurs as one unbroken factor of w. -/
theorem window (S : List Cut) (a n p r : Nat)
    (bound : a+n ≤ (product w S).length) (h : Period (product w S) a n p)
    (long : S.length*p+r < n) :
    ∃ y, ∀ d ≤ p, w (y+d) = read (product w S) (a+r+d) := by
  induction S generalizing a n r with
  | nil =>
    have : (product w []).length = 0 := rfl
    omega
  | cons c S ih =>
    rcases c with ⟨x,m⟩
    rw [prodlen] at bound
    rw [List.length_cons,Nat.add_mul,Nat.one_mul] at long
    by_cases first : a+r+p < m
    · refine ⟨x+(a+r),?_⟩
      intro d hd
      rw [inside w x m S (by omega : a+r+d < m),Nat.add_assoc]
    have pos : 0 < S.length := by
      cases S with
      | nil =>
        have : (product w []).length = 0 := rfl
        omega
      | cons => simp
    have gap : p ≤ S.length*p := by
      simpa using Nat.mul_le_mul_right p pos
    let u := m-a
    let b := a-m
    have hu : a+u = m+b := by omega
    have len : b+(n-u) ≤ (product w S).length := by omega
    have tail (j : Nat) :
        read (product w ((x,m)::S)) (a+u+j) = read (product w S) (b+j) := by
      rw [after w x m S (by omega : m ≤ a+u+j), show a+u+j-m=b+j by omega]
    have pt : Period (product w S) b (n-u) p := by
      intro j hj
      have z := h (u+j) (by omega)
      rw [← Nat.add_assoc,tail, Nat.add_assoc (a+u) j p,tail] at z
      rwa [Nat.add_assoc b]
    obtain ⟨y,hy⟩ := ih b (n-u) (r+p-u) len pt (by omega)
    refine ⟨y,?_⟩
    intro d hd
    rw [hy d hd, Nat.add_assoc b,← tail]
    have z := h (r+d) (by omega)
    rw [← Nat.add_assoc] at z
    rw [show a+u+(r+p-u+d) = a+r+d+p by omega,z]

/-- Every long periodic factor of a product gives a chain of consecutive rotations. -/
noncomputable def toChain (S : List Cut) (a n p m : Nat)
    (bound : a+n ≤ (product w S).length) (h : Period (product w S) a n p)
    (long : S.length*p+m < n) (many : 0 < S.length) : Chain w p m := by
  have hs : ∀ i : Nat, ∃ y, i ≤ m → ∀ d ≤ p, w (y+d) = read (product w S) (a+i+d) := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨y,hy⟩ := window S a n p i bound h (by omega)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  let f := Classical.choose (Classical.skolem.mp hs)
  have ok := Classical.choose_spec (Classical.skolem.mp hs)
  refine ⟨f,?_,?_⟩
  · intro i hi
    have z : p ≤ S.length*p := by simpa using Nat.mul_le_mul_right p many
    exact (ok i hi 0 (by omega)).trans ((h i (by omega)).trans (ok i hi p (by omega)).symm)
  · intro i j d hij hd
    unfold f
    rw [ok i (by omega) (j+d) hd,ok (i+j) hij d (by omega)]
    simp [Nat.add_assoc]

theorem upper (i : Nat) (hi : 0 < i) : Admissible target i (2*i+1) 2 := by
  intro S len a n p hp _ bound h
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  apply Classical.byContradiction
  intro hn
  exact targetBound p hp (toChain S a n p (p/2) bound h (by rw [len]; omega) (by omega))

end Products
