import Digits

namespace Vertical

def inflate (k h x : ℕ) := (10*(x/10^k)+h)*10^k+x%10^k

theorem inflate_eq {k h A b : ℕ} (hb : b < 10^k) :
    inflate k h (A*10^k+b) = (10*A+h)*10^k+b := by
  have q := split_unique (Nat.mod_lt (A*10^k+b) (by omega : 0 < 10^k)) hb
    (show ((A*10^k+b)/10^k)*10^k+(A*10^k+b)%10^k = A*10^k+b by
      rw [mul_comm,Nat.div_add_mod])
  rw [inflate,q.1,q.2]

theorem inflate_inj (k h : ℕ) : Function.Injective (inflate k h) := by
  intro x y e
  have p : 0 < (10:ℕ)^k := by positivity
  have q := split_unique (Nat.mod_lt x p) (Nat.mod_lt y p) e
  have q' : x/10^k=y/10^k := by omega
  have eq := Nat.div_add_mod x (10^k)
  rw [q',q.2,Nat.div_add_mod] at eq
  exact eq.symm

theorem inflate_len {n k x h : ℕ} (hd : Digits n x) (hk : k < n) (hh : h < 10) :
    Digits (n+1) (inflate k h x) := by
  have p : 0 < (10:ℕ)^k := by positivity
  have q := hd.shorten hk (Nat.mod_lt x p)
    (show x = x/10^k*10^k+x%10^k by rw [mul_comm,Nat.div_add_mod])
  have z := q.lengthen (k := 1) (b := h) hh
  rw [show 10^1=(10:ℕ) by rfl,mul_comm] at z
  have := z.lengthen (Nat.mod_lt x p)
  rwa [show n-k+1+k=n+1 by omega] at this

theorem inflate_strict {k h x y : ℕ} (e : x < y) : inflate k h x < inflate k h y := by
  have p := Nat.div_le_div_right (c := 10^k) e.le
  have a := Nat.div_add_mod x (10^k)
  have b := Nat.div_add_mod y (10^k)
  unfold inflate
  nlinarith [Nat.mul_le_mul_left (10^k) p]

theorem duplicate {n N D k h : ℕ} (m : Mark h n N D k) (hh : h < 10) :
    Mark h (n+1) (inflate k h N) (inflate k h D) k ∧
    Mark h (n+1) (inflate k h N) (inflate k h D) (k+1) := by
  obtain ⟨u,v,lt,hk,a,b,c,d,x,y,rfl,rfl,p,e⟩ := m
  have r := inflate_len u hk hh
  have s := inflate_len v hk hh
  have t := inflate_strict (k:=k) (h:=h) lt
  have t₀ : 0 < (10*c+h)*10^k+d := v.pos
  constructor
  · refine ⟨r,s,t,by omega,10*a+h,b,10*c+h,d,x,y,inflate_eq x,inflate_eq y,t₀,?_⟩
    rw [inflate_eq x,inflate_eq y]
    linear_combination 10 * e
  · have hh' : h*10^k+10^k ≤ 10^(k+1) := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right (10^k) (show h+1 ≤ 10 from hh)]
    refine ⟨r,s,t,by omega,a,h*10^k+b,c,h*10^k+d,by omega,by omega,?_,?_,?_,?_⟩
    · rw [inflate_eq x,pow_succ]; ring
    · rw [inflate_eq y,pow_succ]; ring
    · rw [pow_succ]
      nlinarith
    · rw [inflate_eq x,inflate_eq y,pow_succ]
      linear_combination 10 * e

def repeatMark {n h : ℕ} (hh : h < 10) (s : Samples h n) : Multiple h (n+1) :=
  ⟨⟨(inflate s.val.2.2 h s.val.1,inflate s.val.2.2 h s.val.2.1,s.val.2.2),
    (duplicate s.property hh).1⟩,s.val.2.2+1,Nat.succ_ne_self _,(duplicate s.property hh).2⟩

theorem repeat_inj {n h : ℕ} (hh : h < 10) : Function.Injective (@repeatMark n h hh) := by
  rintro ⟨⟨N,D,k⟩,m⟩ ⟨⟨N',D',k'⟩,m'⟩ e
  have a := congrArg (fun x : Multiple h (n+1) => x.val.val) e
  simp [repeatMark] at a
  obtain ⟨a,b,rfl⟩ := a
  apply Subtype.ext
  exact Prod.ext (inflate_inj _ _ a) (Prod.ext (inflate_inj _ _ b) rfl)

theorem transfer (n : ℕ) {h : ℕ} (hh : h < 10) : C h n ≤ R h (n+1) :=
  Nat.card_le_card_of_injective _ (repeat_inj hh)

end Vertical
