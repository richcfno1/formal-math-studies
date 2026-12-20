import Config

namespace Vertical
namespace Valid

theorem decade {j j' u v : ℕ} (a : (u,v) ∈ Sieve.pairs (10^j))
    (b : (u,v) ∈ Sieve.pairs (10^j')) : j ≤ j' := by
  by_contra! lt
  have e := Nat.pow_le_pow_right (by decide : 0 < 10) (show j'+1 ≤ j from lt)
  rw [pow_succ] at e
  have := Sieve.pair_spec a
  have := Sieve.pair_spec b
  have : 0 < (10:ℕ)^j' := by positivity
  omega

theorem primitive {u v u' v' T T' : ℕ} (pt : 0 < T) (c : u.Coprime v) (d : u'.Coprime v')
    (a : T*p u v=T'*p u' v') (b : T*q u v=T'*q u' v') :
    T=T' ∧ u=u' ∧ v=v' := by
  unfold p at a
  unfold q at b
  have x : T*u=T'*u' := by nlinarith
  have y : T*v=T'*v' := by nlinarith
  have e : T=T' := by
    have z : Nat.gcd (T*u) (T*v) = Nat.gcd (T'*u') (T'*v') := by rw [x,y]
    simpa only [Nat.gcd_mul_left,c.gcd_eq_one,d.gcd_eq_one,mul_one] using z
  subst T'
  exact ⟨rfl,Nat.mul_left_cancel pt x,Nat.mul_left_cancel pt y⟩

theorem unique {h m k j u v i s j' u' v' i' s' : ℕ} (hh : 0 < h ∧ h < 10)
    (a : Valid m k j u v i s) (b : Valid m k j' u' v' i' s')
    (a₁ : value h m k j u i s (p u v)=value h m k j' u' i' s' (p u' v'))
    (b₁ : value h m k j u i s (q u v)=value h m k j' u' i' s' (q u' v')) :
    j=j' ∧ u=u' ∧ v=v' ∧ i=i' ∧ s=s' := by
  have e := (a.ready hh (Or.inl rfl)).unique (b.ready hh (Or.inl rfl)) a₁
  have f := (a.ready hh (Or.inr rfl)).unique (b.ready hh (Or.inr rfl)) b₁
  obtain ⟨pu,_,_,_,_,_,c⟩ := Sieve.pair_spec a.pair
  obtain ⟨_,_,_,_,_,_,d⟩ := Sieve.pair_spec b.pair
  obtain ⟨g,rfl,rfl⟩ := primitive (by unfold t; positivity) c d e.1 f.1
  have jd := le_antisymm (decade a.pair b.pair) (decade b.pair a.pair)
  subst j'
  have eq := Nat.mul_right_cancel (show 0 < p u v by unfold p; positivity) e.2
  unfold t at g
  unfold w at eq
  exact ⟨rfl,rfl,rfl,by omega,by omega⟩

end Valid
end Vertical
