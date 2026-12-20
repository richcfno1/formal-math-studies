import Compress

noncomputable section
namespace Twos
open scoped Classical


variable {a b n i j c h H q r t s : ℕ}

theorem rho_bound (hyt : c ≤ h+t) : rho (2^h*q) c ≤ rho q t := by
  unfold rho
  refine le_trans (Nat.div_le_div_right (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) hyt) 3)) ?_
  rw [pow_add,mul_pow,mul_pow,Nat.mul_div_mul_left _ _ (by positivity)]

theorem Build.extend (e : Build (2^h*q) c) (hk : h ≤ H) :
    Build (2^H*q) (H-h+c) := by
  have he := e.scale (H-h)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk] at he
  exact he

theorem reduce (e : Build (2^(H+1)*q) c) (hq : 3 ≤ q) (ho : Odd q)
    (hc : c ≤ H+1+t) (hh : t+rho q t ≤ H+1) :
    ∃ d, Build (2^H*q) d ∧ d+1 ≤ c := by
  obtain ⟨k,r,y,u,_,hr,f,he,hy,hw⟩ := (compress e).resolve_left (nonpower _ hq ho)
  obtain ⟨hu,rfl⟩ := split_unique he ho hr
  have hb := rho_bound (q:=q) (show y ≤ k+t by omega)
  have hk : k ≤ H := by omega
  exact ⟨_,f.extend hk,by omega⟩

theorem stable_step (e : Build (2^s*q) (s+t)) (hq : 3 ≤ q) (ho : Odd q)
    (hs : s ≤ H+1) (hh : t+rho q t ≤ H+1) :
    cost (2^(H+1)*q)=cost (2^H*q)+1 := by
  have he := e.extend hs
  obtain ⟨d,f,hd⟩ := reduce he.optimal hq ho
    (show cost (2^(H+1)*q) ≤ H+1+t by have := he.cost_le;omega) hh
  have hu := f.cost_le
  have hv := (f.optimal.extend (show H ≤ H+1 by omega)).cost_le
  omega

theorem stable (e : Build (2^s*q) (s+t)) (hq : 3 ≤ q) (ho : Odd q)
    (hs : s ≤ H+1) (hh : t+rho q t ≤ H+1) (k : ℕ) :
    cost (2^(H+k)*q)=cost (2^H*q)+k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,stable_step e hq ho (by omega) (by omega),ih]
    omega

/-- A certificate-free effective bound in terms of the odd part only. -/
theorem stable_odds (hq : 3 ≤ q) (ho : Odd q) (hh : q-1+rho q (q-1) ≤ H+1)
    (k : ℕ) : cost (2^(H+k)*q)=cost (2^H*q)+k := by
  apply stable (s:=1) _ hq ho (by omega) hh
  have e := shifted q 0 ho.pos
  rw [zero_add,zero_add] at e
  rw [show 1+(q-1)=q by omega]
  exact e

def cutoff (q : ℕ) := cost (2*q) - 1 + rho q (cost (2*q)-1) - 1

theorem stable_cutoff (hq : 3 ≤ q) (ho : Odd q) (hh : cutoff q ≤ H)
    (k : ℕ) : cost (2^(H+k)*q)=cost (2^H*q)+k := by
  have e := (shifted q 0 ho.pos).optimal
  rw [zero_add,pow_one] at e
  have h0 := e.lower.2.1
  unfold cutoff at hh
  apply stable (s:=1) (t:=cost (2*q)-1) _ hq ho (by omega) (by omega)
  rw [pow_one,show 1+(cost (2*q)-1)=cost (2*q) by omega]
  exact e

end Twos
