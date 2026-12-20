import Limit.Compact

/-! A finite factor is represented by its literal list of letters.
Its exponent is compared by cross multiplication at the least positive period.
The list lemmas are specialized from the independent definitions in project 06. -/
namespace LimitWords

abbrev Word (k : Nat) := List (Fin k)
variable {k : Nat}

/-- There is no upper restriction on p in this definition. -/
def Period (x : Word k) (p : Nat) : Prop :=
  0 < p ∧ x.take (x.length - p) = x.drop p

def LeastPeriod (x : Word k) (p : Nat) : Prop :=
  Period x p ∧ ∀ q, Period x q → p ≤ q

theorem least_exists (x : Word k) (hx : 0 < x.length) : ∃ p, LeastPeriod x p := by
  have first : Period x x.length := ⟨hx, by simp⟩
  suffices ∀ n, Period x n → ∃ p, LeastPeriod x p from this _ first
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases prev : ∃ q, q < n ∧ Period x q
    · obtain ⟨q,lt,ok⟩ := prev
      exact ih q lt ok
    exact ⟨n,h,fun q ok => Nat.le_of_not_lt (fun lt => prev ⟨q,lt,ok⟩)⟩

theorem least_unique {x : Word k} {p q : Nat} (hp : LeastPeriod x p)
    (hq : LeastPeriod x q) : p = q :=
  Nat.le_antisymm (hp.2 _ hq.1) (hq.2 _ hp.1)

/-- A finite consecutive reading of a stream. -/
def seg (f : Nat → Fin k) (i r : Nat) : Word k :=
  List.ofFn (fun j : Fin r => f (i+j.val))

@[simp] theorem seg_len (f : Nat → Fin k) (i r : Nat) : (seg f i r).length = r := by
  simp [seg]

theorem seg_period (f : Nat → Fin k) (i r p : Nat) :
    Period (seg f i r) p ↔ 0 < p ∧
      ∀ j, j+p < r → f (i+j) = f (i+p+j) := by
  unfold Period
  rw [seg_len]
  apply and_congr_right
  intro _
  constructor
  · intro e j hj
    have h : ((seg f i r).take (r-p)).length > j := by simp; omega
    have h' : ((seg f i r).drop p).length > j := by simp; omega
    have eq := congrArg (fun w : Word k => w[j]?) e
    rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
        List.getElem_take, List.getElem_drop] at eq
    simpa only [seg, List.getElem_ofFn, Option.some.injEq,Nat.add_assoc] using eq
  · intro eq
    apply List.ext_getElem (by simp)
    intro j _ hj
    rw [List.getElem_take, List.getElem_drop]
    simp only [List.length_drop, seg_len] at hj
    simpa only [seg, List.getElem_ofFn, Nat.add_assoc] using eq j (by omega)

theorem cover {n : Nat} (f : Fin n → Fin n)
    (h : ∀ x y, x.val < y.val → f x ≠ f y) (v : Fin n) : ∃ x, f x = v := by
  have hn : (List.ofFn f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact h _ _ hij
  apply Classical.byContradiction
  intro he
  have nd : (v :: List.ofFn f).Nodup := List.nodup_cons.mpr
    ⟨fun hm => he (List.mem_ofFn.mp hm),hn⟩
  have bound := nd.length_le_of_subset (l₂ := List.finRange n) (fun {x} _ => List.mem_finRange x)
  simp at bound
  omega

/-- Either two equal symbols occur fewer than n positions apart,
    or the entire prefix of length n+2 has period n. -/
theorem lower_large (n : Nat) (hn : 5 ≤ n) (w : Nat → Fin n) :
    ∃ i r p : Nat, i+r ≤ n+2 ∧ 0 < p ∧ p ≤ r ∧
      (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ n*p ≤ (n-1)*r := by
  by_cases hit : ∃ i j : Nat, i < j ∧ j < n+2 ∧ j-i < n ∧ w i = w j
  · obtain ⟨i,j,hij,hj,hd,eq⟩ := hit
    refine ⟨i,j-i+1,j-i,by omega,by omega,by omega,?_,?_⟩
    · intro t ht
      rw [show i+t=i by omega,show i+(j-i)+t=j by omega]
      exact eq
    · rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
      omega
  have far (i j : Nat) (hij : i < j) (hj : j < n+2) (hd : j-i < n) :
      w i ≠ w j := fun e => hit ⟨i,j,hij,hj,hd,e⟩
  refine ⟨0,n+2,n,by omega,by omega,by omega,?_,?_⟩
  · intro t ht
    have hh : ∀ x y : Fin n, x.val < y.val → w (t+x.val) ≠ w (t+y.val) := by
      intro x y hxy
      exact far _ _ (by omega) (by omega) (by omega)
    obtain ⟨x,hx⟩ := cover (fun z => w (t+z.val)) hh (w (t+n))
    have hz : x.val = 0 := by
      apply Classical.byContradiction
      intro h
      exact far (t+x.val) (t+n) (by omega) (by omega) (by omega) hx
    rw [hz,Nat.add_zero] at hx
    rw [Nat.zero_add,show 0+n+t = t+n by omega]
    exact hx
  · rw [Nat.mul_add,Nat.mul_two,Nat.sub_mul,Nat.one_mul]
    omega

end LimitWords
