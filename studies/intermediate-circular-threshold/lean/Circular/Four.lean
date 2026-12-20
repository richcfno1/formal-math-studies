import Circular.FourCount

/-! A lower bound on four letters by normalized prefix enumeration. -/
namespace Four

abbrev L := Fin 4

private def pack (w : Nat → L) : Nat → Nat
  | 0 => 0
  | n+1 => 4*pack w n + (w n).val

private theorem digit (w : Nat → L) (i j : Nat) :
    pack w (i+1+j) / 4^j % 4 = (w i).val := by
  induction j with
  | zero =>
    rw [Nat.add_zero,pack,Nat.pow_zero,Nat.div_one]
    have := (w i).isLt
    omega
  | succ j ih =>
    have eq : pack w (i+1+j+1) / 4 = pack w (i+1+j) := by
      rw [pack]
      have := (w (i+1+j)).isLt
      omega
    rw [← Nat.add_assoc,Nat.pow_succ',← Nat.div_div_eq_div_mul,eq,ih]

private theorem same_digit {a b e j : Nat} (hj : j < e) (h : a % 4^e = b % 4^e) :
    a / 4^j % 4 = b / 4^j % 4 := by
  have hh := congrArg (fun t : Nat => t % 4^(j+1)) h
  rw [Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 4 hj),
      Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow 4 hj),Nat.pow_succ] at hh
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self b,hh]

private def Witness (w : Nat → L) (m : Nat) :=
  ∃ i r p : Nat, i+r ≤ m ∧ 0 < p ∧ p ≤ r ∧
    (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ 7*p ≤ 5*r

private theorem found (w : Nat → L) (n m : Nat) (h : stops n (pack w n) = true)
    (hn : n ≤ m) : Witness w m := by
  obtain ⟨p,hp,hy⟩ := List.any_eq_true.mp h
  have hpos : 0 < p := by simp at hp; omega
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hy
  let e := excess p
  let i := n-(p+e)
  have he : p+e ≤ n := hy.1
  refine ⟨i,p+e,p,by omega,hpos,by omega,?_,by unfold e excess; omega⟩
  intro j hj
  let k := e-1-j
  have hx := same_digit (show k < excess p by change k < e;omega) hy.2
  rw [Nat.div_div_eq_div_mul,← Nat.pow_add] at hx
  apply Fin.ext
  rw [←digit w (i+j) (p+k),←digit w (i+p+j) k,
      show i+j+1+(p+k)=n by omega,show i+p+j+1+k=n by omega]
  exact hx.symm

private theorem readTree (w : Nat → L) (d n : Nat)
    (h : tree d n (pack w n) = true) : Witness w (n+d) := by
  induction d generalizing n with
  | zero => contradiction
  | succ d ih =>
    have mem : (w n).val ∈ [0,1,2,3] := by
      have := (w n).isLt
      simp
      omega
    rw [tree] at h
    have he := List.all_eq_true.mp h _ mem
    change (stops (n+1) (pack w (n+1)) || tree d (n+1) (pack w (n+1))) = true at he
    rcases Bool.or_eq_true_iff.mp he with hstop|hnext
    · exact found w _ _ hstop (by omega)
    · rw [show n+(d+1) = n+1+d by omega]
      exact ih _ hnext

private def norm (a b c x : L) : L :=
  if x=a then 0 else if x=b then 1 else if x=c then 2 else 3

private theorem normalize : ∀ a b c : L, a ≠ b → a ≠ c → b ≠ c →
    ∀ x y : L, norm a b c x = norm a b c y → x = y := by decide

theorem lower (w : Nat → Fin 4) :
    ∃ i r p : Nat, i+r ≤ 122 ∧ 0 < p ∧ p ≤ r ∧
      (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ 7*p ≤ 5*r := by
  by_cases h01 : w 0 = w 1
  · exact ⟨0,2,1,by decide,by decide,by decide,fun j hj => by
             have : j=0 := by omega
             subst j
             exact h01,by decide⟩
  by_cases h02 : w 0 = w 2
  · exact ⟨0,3,2,by decide,by decide,by decide,fun j hj => by
             have : j=0 := by omega
             subst j
             exact h02,by decide⟩
  by_cases h12 : w 1 = w 2
  · exact ⟨1,2,1,by decide,by decide,by decide,fun j hj => by
             have : j=0 := by omega
             subst j
             exact h12,by decide⟩
  let v := fun i => norm (w 0) (w 1) (w 2) (w i)
  have he : pack v 3 = 6 := by
    simp [pack,v,norm,Ne.symm h01,Ne.symm h02,Ne.symm h12]
  obtain ⟨i,r,p,hi,hp,hpr,eq,hr⟩ := readTree v 119 3 (by rw [he]; exact counted)
  exact ⟨i,r,p,hi,hp,hpr,fun j hj => normalize _ _ _ h01 h02 h12 _ _ (eq j hj),hr⟩

end Four
