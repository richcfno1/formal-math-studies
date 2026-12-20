import Circular.GridFar

/-! Passage from phases to an arbitrarily long circular threshold word. -/
namespace Grid
variable {m A h K : Nat}

/-- A row is read in descending order. Find a fixed odd column within
    the next seven letters, possibly at the beginning of the next row. -/
private theorem marker (sh : Shape m A h) (i : Nat) :
    ∃ j, j ≤ 6 ∧ col A (i+j)%2 = 1 ∧ ¬ zone m (col A (i+j)) := by
  have := sh.min
  have := sh.low
  have ha : 0 < A := by omega
  by_cases zero : col A i = 0
  · have h1 : col A (i+1) = A-1 := by
      rcases row_step i ha with h|h <;> omega
    by_cases odd : (A-1)%2 = 1
    · exact ⟨1,by decide,by omega,by unfold zone; omega⟩
    · have h2 := same_row (i:=i+1) ha (show 1 ≤ col A (i+1) by omega)
      have hh := h2.2
      rw [show i+1+1 = i+2 by omega] at hh
      exact ⟨2,by decide,by omega,by unfold zone; omega⟩
  let j := (col A i - 1)%6
  have hj := same_row (i:=i) ha (show j ≤ col A i by omega)
  exact ⟨j,by omega,by omega,by unfold zone; omega⟩

/-- A fixed odd slot can be matched only in the same column of a row. -/
private theorem marker_align (g : Clock m A K) (sh : Shape m A h) (a b : Nat)
    (eq : word g h a = word g h b) (odd : col A a % 2 = 1)
    (hz : ¬zone m (col A a)) : col A a = col A b := by
  have := sh.low
  have := sh.left
  change mark _ _ (slot _ _ (col A a)) = mark _ _ (slot _ _ (col A b)) at eq
  rw [slot_odd odd] at eq
  have es := mark_fixed g eq hz
  have parity := (slot_range sh (r:=b/A%h) (Nat.mod_lt _ (by omega : 0<h))
    (col_lt b (by omega : 0<A))).2.1
  have hb : col A b%2=1 := by omega
  rwa [slot_odd hb] at es

private theorem off_long (g : Clock m A K) (sh : Shape m A h)
    (i d v : Nat) (hv : 0 < v) (hv' : v < A) (hd : 6 ≤ d)
    (E : Matches g h i (A*d+v) (d+1)) : False := by
  obtain ⟨j,hj,odd,hz⟩ := marker sh i
  have eq := next_match E j (by omega)
  rw [←Nat.add_assoc] at eq
  have he := marker_align g sh _ _ eq odd hz
  rcases offset (i+j) d v hv' with h|h <;> omega

/-- At most one out-of-range slot can occur. Giving it the last
    alphabet symbol preserves equality and inequality of colors. -/
private theorem unclamp (g : Clock m A K) (sh : Shape m A h) (i j : Nat)
    (eq : min (word g h i) A = min (word g h j) A) : word g h i = word g h j := by
  have := word_small g sh i
  have := word_small g sh j
  omega

theorem upper
    (clocks : ∀ m A h : Nat, Shape m A h → ∀ N : Nat, ∃ K, N ≤ K ∧ Nonempty (Clock m A K))
    (aligned : ∀ {m A h K : Nat} (g : Clock m A K) (_sh : Shape m A h) (i d : Nat),
      0 < d → Matches g h i (A*d) (d+1) → h ∣ d)
    (off : ∀ {m A h K : Nat} (g : Clock m A K) (_sh : Shape m A h) (i d v : Nat),
      0 < v → v < A → d ≤ 5 → Matches g h i (A*d+v) (d+1) → False)
    (n : Nat) (hn : 27 ≤ n) (N : Nat) :
    ∃ m, N ≤ m ∧ ∃ w : Nat → Fin n, (∀ i, w (i+m)=w i) ∧
      ∀ i r p : Nat, r ≤ m → 0 < p → p ≤ r →
       (∀ j, j+p < r → w (i+j)=w (i+p+j)) → (n-1)*r ≤ n*p := by
  let A := n-1
  let h := n/2+1
  let m := (n-3)/6
  have sh : Shape m A h := by constructor <;> omega
  have ha : 0 < A := by omega
  have hh : 0 < h := by omega
  obtain ⟨K,hK,⟨g⟩⟩ := clocks m A h sh N
  let w := fun i => (⟨min (word g h i) A,by omega⟩ : Fin n)
  have size : N ≤ A*(h*K) := Nat.le_trans hK (Nat.le_trans
    (Nat.le_mul_of_pos_left K hh) (Nat.le_mul_of_pos_left (h*K) ha))
  refine ⟨A*(h*K),size,w,?_,?_⟩
  · intro i
    apply Fin.ext
    simp only [w,word_per g sh]
  intro i r p hr hp hpr eq
  let d := p/A
  let v := p%A
  have decomp : A*d+v = p := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div p A
  have hv : v < A := Nat.mod_lt _ ha
  by_cases long : p+d < r
  · have E : Matches g h i (A*d+v) (d+1) := by
      intro j hj
      rw [decomp]
      exact unclamp g sh _ _ (congrArg Fin.val (eq j (by omega)))
    by_cases zv : v = 0
    · rw [zv,Nat.add_zero] at E decomp
      have hd : 0 < d := by
        by_cases h0 : d=0
        · rw [h0,Nat.mul_zero] at decomp
          omega
        exact Nat.pos_of_ne_zero h0
      obtain ⟨t,ht⟩ := aligned g sh i d hd E
      rw [ht] at E decomp
      have htpos : 0 < t := by
        by_cases h0 : t=0
        · rw [h0,Nat.mul_zero] at ht
          omega
        omega
      have htk : t < K := by
        by_cases le : K ≤ t
        · have := Nat.mul_le_mul_left A (Nat.mul_le_mul_left h le)
          omega
        omega
      exact False.elim (far g sh i t htpos htk E)
    by_cases sm : d ≤ 5
    · exact False.elim (off g sh i d v (by omega) hv sm E)
    exact False.elim (off_long g sh i d v (by omega) hv (by omega) E)
  · have hb := Nat.mul_le_mul_left A (show r ≤ p+d by omega)
    rw [Nat.mul_add] at hb
    change A*r ≤ n*p
    rw [show n = A+1 by omega,Nat.add_mul,Nat.one_mul]
    omega

end Grid
