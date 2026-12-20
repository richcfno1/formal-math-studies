import Slack

noncomputable section
namespace Campbell
open scoped Classical


/-- A reduced description. Each node carries an exponent of the alphabet maximum. -/
inductive Trace (b : ℕ)
  | atom (k : ℕ) (u : Fin b)
  | op (k : ℕ) (plus : Bool) (l r : Trace b)

variable {b d x y n c i j r s : ℕ}

namespace Trace

def value : Trace b → ℕ
  | atom k u => b^k*(u.val+1)
  | op k p l r => b^k*(if p then l.value+r.value else l.value*r.value)

def mass : Trace b → ℕ
  | atom k _ => k
  | op k _ l r => k+l.mass+r.mass

def nodes : Trace b → ℕ
  | atom .. => 1
  | op _ _ l r => 1+l.nodes+r.nodes

def shift (e : ℕ) : Trace b → Trace b
  | atom k u => atom (e+k) u
  | op k p l r => op (e+k) p l r

end Trace

theorem Trace.shift_eval (e : ℕ) (t : Trace b) : (t.shift e).value = b^e*t.value := by
  cases t <;> simp [value,shift,pow_add,mul_assoc]

theorem Trace.shift_mass (e : ℕ) (t : Trace b) : (t.shift e).mass = e+t.mass := by
  cases t <;> simp [shift,mass,add_assoc]

theorem Trace.shift_nodes (e : ℕ) (t : Trace b) : (t.shift e).nodes=t.nodes := by
  cases t <;> rfl

/-- Exception for a pure power. Every other description pays for its own final node. -/
def Reduced (b d n c : ℕ) : Prop :=
  (∃ k : ℕ, k≤c ∧ n=b^k) ∨
  ∃ (t : Trace b) (r : ℕ), t.value=n ∧ t.mass≤c ∧ t.nodes+1 ≤ 4*r ∧ Budget b d n c r

theorem Reduced.weaken (h : Reduced b d n i) (hb : 2 ≤ b) (hj : i≤j) :
    Reduced b d n j := by
  rcases h with ⟨k,hk,he⟩|⟨t,r,ht,hm,hn,hr⟩
  · exact Or.inl ⟨k,hk.trans hj,he⟩
  exact Or.inr ⟨t,r,ht,hm.trans hj,hn,hr.weaken hb hj⟩

theorem Reduced.leaf (h : Safe b d) (hx : 1≤x) (hu : x≤b) : Reduced b d x 1 := by
  rcases lt_or_eq_of_le hu with hv|hv
  · refine Or.inr ⟨.atom 0 ⟨x-1,by omega⟩,1,?_,by simp [Trace.mass],by simp [Trace.nodes],Budget.leaf h hx hv⟩
    simp [Trace.value,Nat.sub_add_cancel hx]
  exact Or.inl ⟨1,le_rfl,by rw [hv,pow_one]⟩

theorem Reduced.describe (h : Reduced b d n c) (hb : 2 ≤ b) :
    ∃ (t : Trace b) (r : ℕ), t.value=n ∧ t.mass≤c ∧ t.nodes ≤ 4*r+1 ∧ Budget b d n c r := by
  rcases h with ⟨k,hk,rfl⟩|⟨t,r,ht,hm,hn,hr⟩
  · exact ⟨.atom k ⟨0,by omega⟩,0,by simp [Trace.value],hk,le_rfl,
      (Budget.base b d k).weaken hb hk⟩
  exact ⟨t,r,ht,hm,by omega,hr⟩

theorem Reduced.power (h : Reduced b d n c) (hb : 2 ≤ b) (hi : i≤j) :
    Reduced b d (b^i*n) (j+c) := by
  rcases h with ⟨k,hk,rfl⟩|⟨t,r,ht,hm,hn,hr⟩
  · exact Or.inl ⟨i+k,by omega,(pow_add b i k).symm⟩
  refine Or.inr ⟨t.shift i,r,by rw [Trace.shift_eval,ht],?_,?_,?_⟩
  · rw [Trace.shift_mass];omega
  · rw [Trace.shift_nodes];exact hn
  · simpa only [zero_add] using ((Budget.base b d i).weaken hb hi).mul hr

theorem Reduced.product (h : Reduced b d x i) (v : Reduced b d y j) (hb : 2≤b) :
    Reduced b d (x*y) (i+j) := by
  rcases h with ⟨k,hk,rfl⟩|⟨t,r,ht,hm,hn,hr⟩
  · exact v.power hb hk
  rcases v with ⟨k,hk,rfl⟩|⟨u,s,hu,hl,ho,hs⟩
  · rw [mul_comm,add_comm]
    exact Reduced.power (Or.inr ⟨t,r,ht,hm,hn,hr⟩) hb hk
  refine Or.inr ⟨.op 0 false t u,r+s,?_,?_,?_,hr.mul hs⟩
  · simp [Trace.value,ht,hu]
  · simp only [Trace.mass];omega
  · simp only [Trace.nodes];omega

end Campbell
