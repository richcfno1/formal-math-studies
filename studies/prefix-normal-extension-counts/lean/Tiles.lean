import Segments

namespace Prefix
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {w v x y z : Word} {i j t m r a b k q : ℕ} {U V : Finset Word}

def guard (w : Word) := w.length+(w.length+1)
def board (w : Word) (flag : Bool) (x : Word) :=
  zeros w.length ++ (x ++ (zeros w.length ++ [flag]))
def row (w : Word) (flag : Bool) (U : Finset Word) : ℕ → Finset Word
  | 0 => {[]}
  | k+1 => cat (row w flag U k) (U.image (board w flag))

theorem board_len (w : Word) (flag : Bool) (x : Word) :
    (board w flag x).length = x.length + guard w := by
  simp [board,guard]
  omega

theorem board_wt (w : Word) (flag : Bool) (x : Word) :
    wt (board w flag x) = wt x + flag.toNat := by
  simp only [board,wt_app,wt_zeros,zero_add]
  cases flag <;> rfl

theorem row_next {flag : Bool} :
    z ∈ row w flag U (k+1) ↔ ∃ y ∈ row w flag U k, ∃ x ∈ U, y ++ board w flag x=z := by
  simp [row,cat_mem]

theorem row_size (w : Word) (flag : Bool)
    (hu : ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t)
    (hk : y ∈ row w flag U k) :
    y.length=k*(m+guard w) ∧ wt y=k*(t+flag.toNat) := by
  induction k generalizing y with
  | zero =>
    simp only [row,mem_singleton] at hk
    simp [hk]
  | succ k ih =>
    obtain ⟨z,hz,x,hx,rfl⟩ := row_next.mp hk
    obtain ⟨l,_,b⟩ := hu _ hx
    obtain ⟨i,j⟩ := ih hz
    simp [List.length_append,board_len,board_wt,i,j,l,b,Nat.succ_mul]

theorem row_card (w : Word) (flag : Bool)
    (hu : ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t) (k : ℕ) :
    (row w flag U k).card=U.card^k := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    have b : (U.image (board w flag)).card = U.card := by
      apply card_image_of_injOn
      intro x hx y hy e
      exact List.append_inj_left (List.append_inj_right e rfl)
        ((hu _ hx).1.trans (hu _ hy).1.symm)
    rw [row,cat_size (fun _ hx => (row_size w flag hu hx).1),ih,b,pow_succ]

theorem row_fits {flag : Bool} (s : Starts w)
    (hu : ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t)
    (hk : y ∈ row w flag U k) (g : Fits w z) : Fits w (z++y) := by
  induction k generalizing y with
  | zero =>
    simp only [row,mem_singleton] at hk
    simpa [hk] using g
  | succ k ih =>
    obtain ⟨a,ha,x,hx,rfl⟩ := row_next.mp hk
    have d : Fits w [flag] := by
      cases flag
      · exact fits_zeros w 1
      exact fits_one s
    rw [← List.append_assoc]
    exact (ih ha).sep ((hu _ hx).2.1.sep d le_rfl) le_rfl

theorem boosted (s : Starts w)
    (hu : ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t)
    (ne : 0 < U.card) (k : ℕ) :
    k*(t+1) ≤ B w (k*(m+guard w)) := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(row w true U k).card from
    (row_card w true hu k).symm ▸ Nat.pow_pos ne)
  have hf : Fits w y := by
    simpa only [show zeros 0=[] from rfl,List.nil_append] using row_fits s hu hy (fits_zeros w 0)
  obtain ⟨l,d⟩ := row_size w true hu hy
  exact d.symm.trans_le (hf.le l)

theorem row_close (hu : ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t)
    (hk : y ∈ row w false U k) (hi : i ≤ y.length) :
    (m+guard w)*S y i ≤ i*t+(m+guard w)*t ∧
    i*t ≤ (m+guard w)*S y i + (m+guard w)*t := by
  let L := m+guard w
  induction k generalizing y with
  | zero =>
    simp only [row,mem_singleton] at hk
    subst y
    simp at hi
    simp [hi]
  | succ k ih =>
    obtain ⟨z,hz,x,hx,rfl⟩ := row_next.mp hk
    by_cases h : i ≤ z.length
    · rw [S_left _ h]
      exact ih hz h
    obtain ⟨l,c⟩ := row_size w false hu hz
    change z.length=k*L at l
    change wt z=k*t at c
    have b : (z++board w false x).length = k*L + L := by
      rw [List.length_append,l,board_len,(hu _ hx).1]
    have d : wt (z++board w false x) = k*t+t := by
      rw [wt_app,c,board_wt,(hu _ hx).2.2]
      rfl
    have a := S_le (z++board w false x) i
    rw [d] at a
    have b' := S_mono (z++board w false x) (show z.length ≤ i by omega)
    rw [S_left _ le_rfl,S_end,c] at b'
    constructor
    · calc
        _ ≤ L*(k*t+t) := Nat.mul_le_mul_left _ a
        _ = k*L*t+L*t := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right t (by omega)) _
    · calc
        _ ≤ (k*L+L)*t := Nat.mul_le_mul_right _ (by omega)
        _ = L*(k*t)+L*t := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ b') _

theorem row_cross (hu : ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t)
    (hk : y ∈ row w false U k)
    (hl : z.length=(3*t+1)*(m+guard w)) (hb : (3*t+1)*(t+1) ≤ wt z)
    (hi : z.length+i+j≤y.length) :
    S y (z.length+i+j) ≤ wt z + S y i + S y j := by
  let L := m+guard w
  have hp : 0<L := by unfold L guard; omega
  have h : z.length*t + L*t + L*t + L*t ≤ L*wt z := by
    calc
      _ ≤ L*((3*t+1)*(t+1)) := by
        rw [hl]
        unfold L
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  apply Nat.le_of_mul_le_mul_left _ hp
  have a := (row_close hu hk hi).1
  have b := (row_close hu hk (show i≤y.length by omega)).2
  have c := (row_close hu hk (show j≤y.length by omega)).2
  rw [Nat.add_mul (z.length+i) j,Nat.add_mul z.length i] at a
  rw [Nat.mul_add,Nat.mul_add]
  unfold L at *
  omega

theorem row_normal (s : Starts w)
    (hu : ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t)
    (ne : 0<U.card) (hk : y ∈ row w false U k)
    (hl : z.length=(3*t+1)*(m+guard w)) (hf : Fits w z)
    (hz : ∀ i, i≤z.length → S z i = B w i) : Normal (z++y) := by
  have f := row_fits s hu hk hf
  have b : (3*t+1)*(t+1) ≤ wt z := by
    have a := hz z.length le_rfl
    rw [S_end,hl] at a
    rw [a]
    exact boosted s hu ne _
  have small : ∀ i j, j≤z.length →
      S (z++y) (i+j) ≤ S (z++y) i + S (z++y) j := by
    intro i j hj
    rw [S_left _ hj,hz j hj]
    exact f.all _ _
  apply normal_iff.mpr
  apply fits_check
  intro i j hi _
  by_cases a : j≤z.length
  · exact small _ _ a
  by_cases d : i≤z.length
  · rw [Nat.add_comm i j, Nat.add_comm (S _ i)]
    exact small _ _ d
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge d)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge a)
  rw [show z.length+i+(z.length+j)=z.length+(z.length+i+j) by omega,S_after,S_after,S_after]
  simp only [List.length_append] at hi
  have := row_cross hu hk hl b (show z.length+i+j≤y.length by omega)
  omega

end
end Prefix
