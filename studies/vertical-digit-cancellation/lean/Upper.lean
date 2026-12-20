import Offset

namespace Vertical
namespace Upper

abbrev Idx (n : ℕ) := Fin n × Fin n

def J {n : ℕ} (r : Idx n) := min r.2.val (min r.1.val (n-r.1.val-1))

abbrev Bin {n : ℕ} (r : Idx n) :=
  Fin (10^(J r+1)) × Fin (10^(J r+1)) × Fin (10^(n-r.1.val-J r)) ×
  Fin (10^(r.1.val+1-J r)) × Bool

abbrev Code (n : ℕ) := Σ r : Idx n, Bin r

def Match {n : ℕ} (z : Code n) (s : Triple) :=
  z.1.1.val=s.2.2 ∧ Readout z.1.1.val s.1 s.2.1 z.2.1.val z.2.2.1.val
    z.2.2.2.1.val z.2.2.2.2.1.val z.2.2.2.2.2

theorem bound {p x j k : ℕ} (e : 10^j ≤ p) (a : x*p < 10^k) (l : j ≤ k) :
    x < 10^(k-j) := by
  apply (Nat.mul_lt_mul_right (by positivity : 0 < 10^j)).mp
  rw [Nat.pow_sub_mul_pow 10 l]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ e) a

theorem exists_code {n h : ℕ} (hh : 0 < h ∧ h < 10) (s : Samples h n) :
    ∃ z : Code n, Match z s.val := by
  obtain ⟨⟨N,D,k⟩,m⟩ := s
  change Mark h n N D k at m
  have hk := m.2.2.2.1
  obtain ⟨p,q,t,w,side,e,qp,pt,pw,tl,wl⟩ := coordinates hh m
  let j := Nat.log 10 p
  have lo : 10^j ≤ p := Nat.pow_log_le_self _ e.1.ne'
  have hi : p < 10^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lt : j < n-k := Nat.log_lt_of_lt_pow e.1.ne' (show p < 10^(n-k) by nlinarith)
  have lw : j < k+1 := Nat.log_lt_of_lt_pow e.1.ne' (show p < 10^(k+1) by nlinarith)
  let r : Idx n := (⟨k,hk⟩,⟨j,by omega⟩)
  have jr : J r=j := by simp only [J,r]; omega
  refine ⟨⟨r,⟨p,by rw [jr]; exact hi⟩,⟨q,by rw [jr]; exact lt_of_le_of_lt qp hi⟩,
    ⟨t,?_⟩,⟨w,?_⟩,side⟩,rfl,e⟩
  · rw [jr]
    exact bound lo tl lt.le
  · rw [jr]
    exact bound lo (by rw [mul_comm]; exact wl) lw.le

theorem size {n : ℕ} (r : Idx n) : Nat.card (Bin r) = 2000*10^n := by
  have e : J r+1+(J r+1)+(n-r.1.val-J r)+(r.1.val+1-J r)=3+n := by unfold J; omega
  simp only [Bin,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  calc
    _ = 10^(J r+1)*10^(J r+1)*10^(n-r.1.val-J r)*10^(r.1.val+1-J r)*2 := by ring
    _ = _ := by rw [← pow_add,← pow_add,← pow_add,e,pow_add]; ring

theorem code_card (n : ℕ) : Nat.card (Code n) = 2000*(n^2*10^n) := by
  unfold Code
  rw [Nat.card_sigma]
  simp only [size,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  ring

theorem compress {n h : ℕ} (hh : 0 < h ∧ h < 10) : C h n ≤ Nat.card (Code n) := by
  choose f hf using (exists_code (n:=n) hh)
  apply Nat.card_le_card_of_injective f
  intro x y e
  have a := hf x
  have b := hf y
  rw [e] at a
  obtain ⟨e₁,e₂⟩ := unique a.2 b.2
  exact Subtype.ext (Prod.ext e₁ (Prod.ext e₂ (a.1.symm.trans b.1)))

end Upper

theorem upper (n : ℕ) {h : ℕ} (hh : 0 < h ∧ h < 10) : C h n ≤ 2000*(n^2*10^n) :=
  (Upper.compress hh).trans_eq (Upper.code_card _)

theorem subcount (h n : ℕ) : R h n ≤ C h n :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end Vertical
