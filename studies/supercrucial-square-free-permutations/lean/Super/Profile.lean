import Super.Core
import Super.Mirror

namespace Super

def edge : Seq := fun i =>
  ([0,14,13,2,4,12,5,1,11,15,10,6,7,9,8,3] : List Nat)[i]?.getD 0

theorem edge_perm : Perm edge 16 := by
  have h : ∀ i j : Fin 16, edge i.val = edge j.val → i.val = j.val := by decide +kernel
  have g : ∀ i : Fin 16, edge i.val < 16 := by decide +kernel
  exact ⟨fun i j hi hj => h ⟨i,hi⟩ ⟨j,hj⟩,fun i hi => g ⟨i,hi⟩⟩

def specified (i j : Nat) : Bool := lev i != 2 || lev j != 2

def order (i j : Nat) : Bool := lev i < lev j || (lev i == lev j && j < i)

/-- Only the comparisons of two recursive positions are left unspecified. -/
structure Profile (w : Seq) (m : Nat) : Prop where
  initial : ∀ i, i<16 → w i = edge i
  above : ∀ i, i<m → 16 ≤ w (16+i)
  inner : ∀ i j, i<m → j<m → specified i j = true →
    cmp w (16+i) (16+j) = order i j

def join (m : Nat) (v : Seq) (i : Nat) :=
  if i<16 then edge i else if i<16+m then 16+core m v (i-16)
  else 5*m+31 - edge (m+32-1-i)

variable {m i j : Nat} {v : Seq}

theorem join_first (hi : i<16) : join m v i = edge i := by simp [join,hi]

theorem join_core (hi : i<m) : join m v (16+i) = 16+core m v i := by
  simp [join,hi,show ¬ 16+i<16 by omega]

theorem join_last (hi : 16+m ≤ i) :
    join m v i = 5*m+31 - edge (m+32-1-i) := by
  simp [join, show ¬ i<16 by omega, show ¬ i<16+m by omega]

theorem join_bound (h : Perm v ((m+1)/4)) : Bound (5*m+31) (m+32) (join m v) := by
  intro i hi
  unfold join
  split
  · exact Nat.le_trans (Nat.le_of_lt (edge_perm.2 i (by omega))) (by omega)
  split
  · have := core_bound h (i:=i-16) (by omega)
    omega
  · omega

theorem join_inj (h : Perm v ((m+1)/4)) : Distinct (join m v) (m+32) := by
  intro i j hi hj e
  have a (x : Nat) : 16+m ≤ x → edge (m+32-1-x)<16 := fun _ => edge_perm.2 _ (by omega)
  have li := a i
  have lj := a j
  have fi : i<16 → edge i<16 := edge_perm.2 _
  have fj : j<16 → edge j<16 := edge_perm.2 _
  have ci : 16 ≤ i → i<16+m → core m v (i-16)<5*m :=
    fun _ _ => core_bound h (by omega)
  have cj : 16 ≤ j → j<16+m → core m v (j-16)<5*m :=
    fun _ _ => core_bound h (by omega)
  unfold join at e
  repeat' first | split at e | omega
  all_goals
    first
    | exact edge_perm.1 i j (by omega) (by omega) e
    | have := core_inj h (i-16) (j-16) (by omega) (by omega) (by omega)
      omega
    | have := edge_perm.1 (m+32-1-i) (m+32-1-j) (by omega) (by omega) (by omega)
      omega

theorem core_order (h : Perm v ((m+1)/4)) (hi : i<m) (hj : j<m)
    (e : specified i j = true) : cmp (core m v) i j = order i j := by
  by_cases a : lev i = lev j
  · have ne : lev i ≠ 2 := by
      intro z
      simp [specified,z,← a] at e
    have ni : ¬i%4=2 := fun t => ne ((lev_two _).mpr t)
    have nj : ¬j%4=2 := fun t => ne (a.trans ((lev_two _).mpr t))
    simp [cmp,core,weight,ni,nj,a,order]
    omega
  · rw [level_cmp h hi hj a]
    simp [order,a]

theorem join_profile (h : Perm v ((m+1)/4)) : Profile (join m v) m := by
  refine ⟨fun _ hi => join_first hi,fun _ hi => by rw [join_core hi]; omega, ?_⟩
  intro i j hi hj e
  rw [← core_order h hi hj e]
  simp [cmp,join_core hi,join_core hj]

theorem lev_rev (hm : m%8=5) (hi : i<m) : lev (m-1-i) + lev i = 4 := by
  unfold lev
  repeat' first | split | omega

theorem join_mirror (h : Perm v ((m+1)/4)) (hm : m%8=5) :
    Profile (mirror (5*m+31) (m+32) (join m v)) m := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    unfold mirror
    rw [join_last (by omega), show m+32-1-(m+32-1-i) = i by omega]
    have := edge_perm.2 i hi
    omega
  · intro i hi
    unfold mirror
    rw [show m+32-1-(16+i) = 16+(m-1-i) by omega,join_core (by omega)]
    have := core_bound h (i:=m-1-i) (by omega)
    omega
  · intro i j hi hj e
    have a := lev_rev hm hi
    have b := lev_rev hm hj
    have f : specified (m-1-j) (m-1-i) = true := by
      simp [specified] at e ⊢
      omega
    rw [mirror_cmp (join_bound h) (by omega) (by omega),
        show m+32-1-(16+i) = 16+(m-1-i) by omega,
        show m+32-1-(16+j) = 16+(m-1-j) by omega,
        (join_profile h).inner _ _ (by omega) (by omega) f]
    apply Bool.eq_iff_iff.mpr
    simp [order]
    omega

end Super
