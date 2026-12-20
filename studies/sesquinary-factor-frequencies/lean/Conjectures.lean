import Mirror
noncomputable section
namespace SQ
open Filter Topology

theorem read_mirror (l : ℕ) (u : Word) : read l (mirror l u) = (read l u).reverse := by
  induction l generalizing u with
  | zero => rfl
  | succ l ih =>
    rw [read,read,List.reverse_cons]
    have e : read l (fun j => mirror (l+1) u (j+1)) = read l (mirror l u) := by
      apply read_congr
      intro j hj
      simp only [mirror]
      congr 1
      omega
    rw [e,ih]
    have aux (k : ℕ) (v : Word) :
        read (k+1) v = read k v ++ [v k] := by
      induction k generalizing v with
      | zero => rfl
      | succ k hk =>
        rw [read,hk]
        rfl
    have he := congrArg List.reverse (aux l u)
    rw [read,List.reverse_cons,List.reverse_append,List.reverse_singleton,List.singleton_append] at he
    exact he.symm

theorem test_rev (b : List Bool) : test b.reverse = rev b.length (test b) := by
  funext u
  have h : read b.length u = b.reverse ↔ (read b.length u).reverse = b := by
    constructor
    · intro e
      rw [e,List.reverse_reverse]
    · intro e
      exact (List.reverse_reverse _).symm.trans (congrArg List.reverse e)
  simp only [rev,test,List.length_reverse,read_mirror,h]

theorem reversal (x : Bool) (b : List Bool) : freq (seq x) b.reverse = freq (seq x) b := by
  rw [freq,freq,test_rev]
  symm
  cases x
  · exact sub_eq_zero.mp (reverse_t (test_local b))
  · exact sub_eq_zero.mp (reverse_x (test_local b))

theorem pair_x (a b : Bool) :
    freq X [a,b] = if a=b then 1/10 else 4/10 := by
  rw [freq,mean_x2 (test_local [a,b])]
  cases a <;> cases b <;> norm_num [test,read,seed]

theorem pair_t (a b : Bool) :
    freq t [a,b] = if a=b then 3/10 else 2/10 := by
  rw [freq,mean_t2 (test_local [a,b])]
  cases a <;> cases b <;> norm_num [test,read,seed]

theorem conjecture7 :
    (∀ b : List Bool, Tendsto (density X b 1 0) atTop (𝓝 (freq X b))) ∧
    freq X [false,false] = 1/10 ∧ freq X [false,true] = 4/10 :=
  ⟨fun b => (all_coprime true b (by decide : Nat.Coprime 3 1)).tendsto 0,
    pair_x _ _, pair_x _ _⟩

theorem conjecture8 (b : List Bool) : freq X (b.map Bool.not) = freq X b :=
  complement true b

theorem conjecture9 (b : List Bool) : freq X b.reverse = freq X b := reversal true b

end SQ
