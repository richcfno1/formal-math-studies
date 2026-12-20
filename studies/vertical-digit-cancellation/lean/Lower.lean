import Recover

namespace Vertical
namespace Lower

abbrev Index (n : ℕ) := Fin (n/4) × Fin (n/4)
def K {n : ℕ} (r : Index n) := r.1.val+n/4+4
def J {n : ℕ} (r : Index n) := r.2.val
def M {n : ℕ} (r : Index n) := n-K r-1

abbrev Cell {n : ℕ} (r : Index n) := ↥(Sieve.pairs (10^J r)) ×
  Fin (10^(M r-J r-4)) × Fin (10^(K r-J r-4))

abbrev Supply (n : ℕ) := Σ r : Index n, Cell (n:=n) r

theorem widths {n : ℕ} (hn : 36 ≤ n) (r : Index n) :
    J r+4 ≤ M r ∧ J r+4 ≤ K r ∧ M r+1+K r=n := by
  unfold M J K
  omega

theorem inside {n : ℕ} (hn : 36 ≤ n) (r : Index n) (x : Cell r) :
    Valid (M r) (K r) (J r) x.1.val.1 x.1.val.2 x.2.1.val x.2.2.val :=
  ⟨(widths hn r).1,(widths hn r).2.1,x.1.property,x.2.1.isLt,x.2.2.isLt⟩

def atRow {n : ℕ} (h : ℕ) (r : Index n) (x : Cell r) (f : ℕ → ℕ → ℕ) :=
  Valid.value h (M r) (K r) (J r) x.1.val.1 x.2.1.val x.2.2.val (f x.1.val.1 x.1.val.2)

def pack {n h : ℕ} (hn : 36 ≤ n) (hh : 0 < h ∧ h < 10) (x : Supply n) : Samples h n :=
  ⟨(atRow h x.1 x.2 p,atRow h x.1 x.2 q,K x.1),by
    have e := (inside hn x.1 x.2).mark hh
    rw [(widths hn x.1).2.2] at e
    exact e⟩

theorem pack_inj {n h : ℕ} (hn : 36 ≤ n) (hh : 0 < h ∧ h < 10) :
    Function.Injective (pack hn hh) := by
  rintro ⟨r,x⟩ ⟨r',x'⟩ e
  have eq := congrArg (fun z : Samples h n => z.val) e
  simp only [pack,Prod.mk.injEq] at eq
  have ek : K r=K r' := eq.2.2
  have em : M r=M r' := by unfold M; rw [ek]
  have a := inside hn r x
  have e₁ := eq.1
  have e₂ := eq.2.1
  unfold atRow at e₁ e₂
  rw (config := {occs := .pos [1]}) [em,ek] at a e₁ e₂
  obtain ⟨ej,eu,ev,ei,es⟩ := a.unique hh (inside hn r' x') e₁ e₂
  have er : r=r' := by
    unfold K at ek
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext ej)
  subst r'
  have ex : x=x' := Prod.ext (Subtype.ext (Prod.ext eu ev)) (Prod.ext (Fin.ext ei) (Fin.ext es))
  rw [ex]

theorem cell_size {n : ℕ} (hn : 36 ≤ n) (r : Index n) :
    10^n ≤ 48*10^9*Nat.card (Cell r) := by
  obtain ⟨l,a,e⟩ := widths hn r
  have z : n = 9+J r+J r+(M r-J r-4)+(K r-J r-4) := by omega
  simp only [Cell,Fintype.card_prod,Fintype.card_fin,Nat.card_eq_fintype_card,Fintype.card_coe]
  calc
    _ = 10^9 * (10^J r*10^J r) * (10^(M r-J r-4)*10^(K r-J r-4)) := by
      simp only [← pow_add]; congr 1; omega
    _ ≤ 10^9 * (48*(Sieve.pairs (10^J r)).card) *
        (10^(M r-J r-4)*10^(K r-J r-4)) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Sieve.enough _))
    _ = _ := by ring

theorem count {n : ℕ} (hn : 36 ≤ n) :
    n^2 * 10^n ≤ 1200*10^9*Nat.card (Supply n) := by
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun (r : Index n) _ => cell_size hn r)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    smul_eq_mul,← Finset.mul_sum,← Nat.card_sigma] at e
  have z := Nat.mul_self_le_mul_self (show n ≤ 5*(n/4) by omega)
  unfold Supply
  nlinarith [Nat.mul_le_mul_right (10^n) z]

end Lower

theorem lower {n h : ℕ} (hn : 36 ≤ n) (hh : 0 < h ∧ h < 10) :
    n^2*10^n ≤ 1200*10^9*C h n :=
  (Lower.count hn).trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _
    (Lower.pack_inj hn hh)))

end Vertical
