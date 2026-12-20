import Optimal
namespace Borders

def Twin (w v : Word) (n : Nat) :=
  ∃ b : Bool, ∀ i<n, w i=(v i ^^ b)

variable {w v u z : Word} {n m a b : Nat}

theorem Twin.free (q : Twin w v n) (g : Free v n) : Free w n := by
  obtain ⟨bit,h⟩ := q
  intro i d hd lim copy
  apply g i d hd lim
  intro j hj
  have e := copy j hj
  rw [h _ (by omega),h _ (by omega),Bool.xor_left_inj] at e
  exact e

theorem Twin.count_eq (q : Twin w v n) : count w n = count v n := by
  obtain ⟨bit,h⟩ := q
  have s : periods w n = periods v n := by
    ext d
    rw [mem_periods,mem_periods]
    suffices x : Period w n d ↔ Period v n d by rw [x]
    unfold Period
    apply forall_congr'
    intro i
    exact imp_congr_right (fun t => by rw [h _ (by omega),h _ t,Bool.xor_left_inj])
  rw [count,s,count]

theorem Twin.lift (q : Twin v z m) (f : Cut w n v m a b) (e : Cut u n z m a b) :
    Twin w u n := by
  have := f.size
  obtain ⟨bit,h⟩ := q
  refine ⟨bit,?_⟩
  intro i hi
  rw [f.read _ hi,e.read _ hi,crop,crop,mu,mu,h _ (by omega)]
  split
  · rfl
  · exact (by decide : ∀ x y : Bool, (!(x ^^ y))=((!x) ^^ y)) _ _

def seedTest (w : Word) :=
  !(checkFree w 12 true) || !(ends w (rhs w 12) (fun _ => true) 11 == 3) ||
    every (fun i => w i == (seed i ^^ w 0)) 12

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seed_checked : every (fun x => seedTest (Nat.testBit x)) (2^12) := by
  decide +kernel

theorem seed_unique (h : Near w 12) (g : Optimal w 12) : Twin w seed 12 := by
  have z : count w 12=3 := by
    unfold Optimal at g
    apply Nat.pow_right_injective (by decide : 2≤4)
    change 4^count w 12=64
    omega
  obtain ⟨x,b,r⟩ := pack w 12
  have q := every_iff.mp seed_checked x b
  unfold seedTest at q
  have v := near_check h r
  have c : ends (Nat.testBit x) (rhs (Nat.testBit x) 12) (fun _ => true) 11 = 3 := by
    rw [←count_congr r,direct (by decide)] at z
    exact z
  simp only [v,c,beq_self_eq_true,Bool.not_true,Bool.false_or] at q
  refine ⟨Nat.testBit x 0,?_⟩
  intro i hi
  rw [← r i hi]
  exact beq_iff_eq.mp (every_iff.mp q i hi)

end Borders
