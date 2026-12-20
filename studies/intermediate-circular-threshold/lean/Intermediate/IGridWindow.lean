import Intermediate.IGridClosureSpec
import Intermediate.IGridRegular
import Intermediate.IGridTokenRead
import Intermediate.IGridToken

/-!
A period shorter than 64*A*B can see at most one exceptional end.
To use local results we first shift a comparison by one full period.
-/
namespace IGrid

variable {m A h B Q L T : Nat} {sp : Nat → Bool}
    {mask : Nat → Nat → Bool} {P : Nat → Nat → Nat} {batch : Nat → Nat}

structure Reading (m A h B T : Nat) (sp : Nat → Bool)
    (mask : Nat → Nat → Bool) (P : Nat → Nat → Nat) (batch W : Nat → Nat) : Prop where
  read : ∀ k j, j<B → (sp (k+8*T-1)=false ∨ seamLen m A≤j) →
    W (batch k+j)=P k (slot A h (j/A) (A-1-j%A))
  next : ∀ k x, x<A → W (batch k+B+(A-1-x)) =
    P k (if mask k (x/6) then spin m x else x)

namespace Circuit
variable (C : Circuit m A B Q L T sp mask P batch)
include C

theorem size (k : Nat) : batch k+B ≤ batch (k+1) ∧ batch (k+1) ≤ batch k+B+1 := by
  rw [C.step]
  cases sp k <;> simp

theorem spans (k d : Nat) :
    batch k + d*B ≤ batch (k+d) ∧ batch (k+d) ≤ batch k+d*B+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := C.size (k+d)
    rw [Nat.succ_mul,← Nat.add_assoc k d 1]
    omega

theorem contain (hb : 0 < B) (i : Nat) : ∃ k, batch k ≤ i ∧ i < batch (k+1) := by
  induction i with
  | zero =>
    have := C.size 0
    exact ⟨0,Nat.le_of_eq C.zero,by omega⟩
  | succ i ih =>
    obtain ⟨k,l,r⟩ := ih
    by_cases H : i+1 < batch (k+1)
    · exact ⟨k,by omega,H⟩
    have := C.size (k+1)
    exact ⟨k+1,by omega,by omega⟩

theorem one {x y : Nat} (sx : sp x = true) (sy : sp y = true)
    (left : x < y+Q) (right : y < x+Q) : x=y := by
  have hx := Nat.dvd_of_mod_eq_zero (C.rare x sx)
  have hy := Nat.dvd_of_mod_eq_zero (C.rare y sy)
  have unique (a b : Nat) (ha : Q ∣ a+1) (hb : Q ∣ b+1)
      (h : a < b+Q) : a ≤ b := by
    by_cases lt : b < a
    · have := Nat.le_of_dvd (show 0 < a+1-(b+1) by omega) (Nat.dvd_sub ha hb)
      omega
    omega
  exact Nat.le_antisymm (unique _ _ hx hy left) (unique _ _ hy hx right)

theorem plain (gs : Guards m A mask) (h : Nat) (k D : Nat)
    (ord : ∀ j, k ≤ j → j < k+D → sp j=false) :
    Regular m A h B P mask k D :=
  ⟨C.inj, fun u x l r _ => C.ordinary u x (ord u l r), gs.evens⟩

theorem linear {k d : Nat} (ord : ∀ j, k≤j → j<k+d → sp j=false) :
    batch (k+d)=batch k+d*B := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,C.step,ord _ (by omega) (by omega),ih (fun j l r => ord j l (by omega)),
       Nat.succ_mul,Bool.toNat_false]
    omega

theorem start (hq : 2 ≤ Q) (hb : 0 < B) (ht : 0 < T) (i : Nat) :
    ∃ k, 0 < k ∧ sp (k-1)=false ∧ batch k ≤ i+L ∧ i+L < batch k+2*B+2 := by
  have b2 := C.spans 2 (8*T-2)
  rw [show 2+(8*T-2)=0+8*T by omega, C.per,C.zero] at b2
  obtain ⟨x,l,r⟩ := C.contain hb (i+L)
  have hi : 2 ≤ x := by
    by_cases lt : x < 2
    · have w := C.spans (x+1) (2-(x+1))
      rw [Nat.add_sub_of_le (by omega : x+1 ≤ 2)] at w
      omega
    omega
  have b := C.size x
  by_cases special : sp (x-1)=true
  · have s := C.size (x-1)
    rw [Nat.sub_add_cancel (by omega)] at s
    refine ⟨x-1,by omega,?_,by omega,by omega⟩
    apply Bool.eq_false_iff.mpr
    intro e
    have := C.one e special (by omega) (by omega)
    omega
  exact ⟨x,by omega,Bool.eq_false_iff.mpr special,l,by omega⟩

/-- On a stretch of unbroken batches, shift all physical positions
back to multiples of B. A partial first row can be discarded. -/
theorem region {W : Nat → Nat} (R : Reading m A h B T sp mask P batch W)
    (hb : B=A*h) (ha : 0<A) (hh : 0<h) (k D drop : Nat)
    (ord : ∀ t, k≤t → t<k+D → sp t=false)
    (first : sp (k+8*T-1)=false ∨ seamLen m A≤drop)
    (x : Nat) (lo : k*B+drop ≤ x) (hi : x<(k+D+1)*B) :
    W (batch k+(x-k*B))=regularWord P A h x := by
  have b : 0<B := hb.symm ▸ Nat.mul_pos ha hh
  let j := x/B
  have lj : k ≤ j := (Nat.le_div_iff_mul_le b).mpr (by omega)
  have rj : j ≤ k+D := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul b).mpr hi)
  have p := C.linear (k:=k) (d:=j-k) (fun t l r => ord t l (by omega))
  rw [Nat.add_sub_of_le lj] at p
  have e := Nat.div_add_mod x B
  rw [Nat.mul_comm] at e
  change j*B+x%B=x at e
  have eq : j*B=k*B+(j-k)*B := by rw [← Nat.add_mul,Nat.add_sub_of_le lj]
  have ok : sp (j+8*T-1)=false ∨ seamLen m A≤x%B := by
    by_cases same : j=k
    · rw [same] at e ⊢
      rcases first with f|f
      · exact Or.inl f
      · exact Or.inr (by omega)
    · left
      rw [show j+8*T-1=j-1+8*T by omega,C.sper]
      exact ord _ (by omega) (by omega)
  have read := R.read j (x%B) (Nat.mod_lt x b) ok
  have dx : x/A/h=j := by rw [Nat.div_div_eq_div_mul,← hb]
  have dr : (x%B)/A=x/A%h := by
    rw [hb,Nat.mod_mul_right_div_self]
  have dc : x%B%A=x%A := by
    rw [hb, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
  rw [dr,dc,←dx] at read
  rw [show batch k+(x-k*B)=batch j+x%B by omega,←dx]
  exact read

end Circuit
end IGrid
