import Powers

namespace Center

def mirror (A : M) (a : ℤ) := mul (mul A (symbol (a-1))) (tr A)

def residual (A : M) (a d : ℤ) := A.p*d-2*a*A.q-A.s

def factor (A : M) (a : ℤ) := (a-1)*A.p+2*A.q

theorem mat_inner (w : List ℤ) (a : ℤ) :
    mat (inner w a) = mirror (mat (wing w)) a := by
  rw [inner,mat_append,mat_append,mat_reverse,mat,mat,mul_unit]; rfl

theorem symmetric (w : List ℤ) (a : ℤ) :
    (mat (inner w a)).r=(mat (inner w a)).q := by
  rw [mat_inner]
  simp only [mirror,mul,symbol,tr]; ring

theorem obstruction (A : M) (a d : ℤ) :
    A.p * residual (mirror A a) a d =
    (A.p^2*d-2*a*A.p*A.r-A.r^2)*factor A a - 2*det A*(a*A.p+A.r) := by
  simp only [residual,mirror,mul,symbol,tr,det,factor]
  ring

theorem forced {A : M} (h : valid A) {a d : ℤ} (ha : 2 ≤ a)
    (he : residual (mirror A a) a d = 0) : A.p+A.r=2*A.q := by
  obtain ⟨hrp,hr,_,_,hpq,hqp,hu⟩ := h
  have ho := obstruction A a d
  rw [he] at ho
  let k := det A * (A.p^2*d-2*a*A.p*A.r-A.r^2)
  have hk : k*factor A a = 2*(a*A.p+A.r) := by
    unfold k
    linear_combination -det A * ho + 2*(a*A.p+A.r)*hu
  have h₁ : factor A a < 2*(a*A.p+A.r) := by unfold factor; nlinarith
  have h₂ : 2*(a*A.p+A.r) < 3*factor A a := by unfold factor; nlinarith
  have hf : 0 < factor A a := by unfold factor; nlinarith
  have hk₁ : 1 < k := by by_contra! hc; nlinarith
  have hk₂ : k < 3 := by by_contra! hc; nlinarith
  rw [show k=2 by omega] at hk
  unfold factor at hk
  nlinarith

theorem balanced_iff {A : M} (h : valid A) {a d : ℤ} (ha : 2 ≤ a) :
    residual (mirror A a) a d = 0 ↔
    A.p+A.r=2*A.q ∧ d*A.p=2*a*A.r+2*A.s-A.r := by
  have hf : 0 < factor A a := by
    obtain ⟨hrp,hr,_,_,hpq,_,_⟩ := h
    unfold factor
    nlinarith
  have hh (hc : A.p+A.r=2*A.q) :
      residual (mirror A a) a d = (d*A.p-2*a*A.r-2*A.s+A.r)*factor A a := by
    simp only [residual,mirror,mul,symbol,tr,factor]
    linear_combination (A.r-2*A.s-a*A.r) * hc
  constructor
  · intro he
    have hc := forced h ha he
    rw [hh hc] at he
    exact ⟨hc,by have := (mul_eq_zero.mp he).resolve_right hf.ne'; omega⟩
  · rintro ⟨hc,he⟩
    rw [hh hc]
    have hz : d*A.p-2*a*A.r-2*A.s+A.r=0 := by omega
    rw [hz,zero_mul]

def start (A : M) := det A * A.q * (A.s-A.q)

def offset (A : M) := 2*det A*A.s*(A.s-A.q)+1

def initial (A : M) (n : ℤ) := A.p*n + start A

def delta (A : M) (n : ℤ) := 2*A.r*n + offset A

def radicand (A : M) (n : ℤ) := initial A n ^ 2 + delta A n

theorem constructed {A : M} (h : valid A) (hc : A.p+A.r=2*A.q) (n : ℤ) :
    delta A n * A.p=2*initial A n*A.r+2*A.s-A.r := by
  have hu := h.2.2.2.2.2.2
  simp only [delta,initial,offset,start,det] at hu ⊢
  linear_combination 2*(A.s-A.q)*hu + hc

theorem between {A : M} (h : valid A) {a d : ℤ} (ha : 2 ≤ a)
    (he : d*A.p=2*a*A.r+2*A.s-A.r) : 0 < d ∧ d < 2*a+1 := by
  obtain ⟨hrp,hr,hs,hsr,_,_,_⟩ := h
  constructor <;> by_contra! hc <;> nlinarith

end Center
