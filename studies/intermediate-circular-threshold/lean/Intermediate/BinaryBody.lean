import Intermediate.BinaryCert

/-!
# Realising both prescribed ends of an overlap-free body

At any prescribed positive distance d a sufficiently long overlap-free
source admits equal and unequal pairs. Otherwise d or 2d would be a period.
Normalise the first letter to zero, substitute eight times, then take a cut.
-/
namespace Intermediate.Binary

open Small.Binary

private def iter (w : Nat → Fin 2) : Nat → Nat → Fin 2
  | 0 => w
  | n+1 => expand (iter w n)

private theorem iter_block (w : Nat → Fin 2) (k i j : Nat) (hj : j < 2^k) :
    iter w k (2^k*i+j) = iter (fun _ => w i) k j := by
  induction k generalizing j with
  | zero =>
    rw [show j=0 by omega]
    simp [iter]
  | succ k ih =>
    rw [iter,iter]
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    rw [Nat.pow_succ] at hj
    unfold expand
    rw [show (2*(2^k*i)+j)/2 = 2^k*i + j/2 by omega,
      show (2*(2^k*i)+j)%2 = j%2 by omega,ih _ (by omega)]

set_option maxRecDepth 4096 in
private theorem tile_correct : ∀ b : Fin 2, ∀ j : Fin 256,
    iter (fun _ => b) 8 j = bit (tile b) j := by decide +kernel

private theorem read_block (w : Nat → Fin 2) (i j : Nat) (hj : j < 256) :
    iter w 8 (256*i+j) = bit (tile (w i)) j :=
  (iter_block w 8 i j hj).trans (tile_correct (w i) ⟨j,hj⟩)

private theorem iter_safe {m : Nat} {w : Nat → Fin 2} (hm : 2 ≤ m) (hs : Safe m w)
    (k : Nat) : Safe m (iter w k) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    intro i p hp hp' he
    exact preserve hm ih i p hp (by omega) he

private def normal (a b : Fin 2) : Fin 2 := if b=a then 0 else 1

private theorem normal_inj : ∀ a b c : Fin 2, normal a b = normal a c → b = c := by decide

private theorem source (m d : Nat) (hd : 0 < d) (b : Fin 2) :
    ∃ v : Nat → Fin 2, Safe m v ∧ v 0 = 0 ∧ v d = b := by
  obtain ⟨l,_,hl,w,_,hs⟩ := build (2*d+m+1)
  have hit : ∃ a, normal (w a) (w (a+d)) = b := by
    apply Classical.byContradiction
    intro no
    have skip (a : Nat) : normal (w a) (w (a+d)) ≠ b := fun e => no ⟨a,e⟩
    have rule : ∀ x y z t : Fin 2, normal x y ≠ t → normal y z ≠ t → x = z := by decide
    apply hs 0 (2*d) (by omega) (by omega)
    intro j _
    rw [show 0+2*d+j = 0+j+d+d by omega]
    exact rule _ _ _ b (skip (0+j)) (skip (0+j+d))
  obtain ⟨a,ha⟩ := hit
  refine ⟨fun i => normal (w a) (w (a+i)), ?_, by simp [normal], ha⟩
  intro i p hp hp' he
  apply hs (a+i) p hp (by omega)
  intro j hj
  rw [Nat.add_assoc a i j,Nat.add_assoc a i p,Nat.add_assoc a (i+p) j]
  exact normal_inj _ _ _ (he j hj)

theorem body {m : Nat} (hm : 512 ≤ m) {z : Join} (h : Ready z (m%256)) :
    ∃ f : Nat → Fin 2, Safe m f ∧
      (∀ j, j < 61 → f j = bit (tile 0) (z.a+j)) ∧
      (∀ j, j < 61 → f (m-70+j) = bit (tile z.b) (z.s-61+j)) := by
  obtain ⟨ha,hs,hs',hr,_,_⟩ := h
  let d := (z.a + (m-9) - z.s)/256
  have hd : 0 < d := by unfold d; omega
  have span : z.a + (m-9) = 256*d + z.s := by unfold d; omega
  obtain ⟨v,hv,h₀,h₁⟩ := source m d hd z.b
  refine ⟨fun i => iter v 8 (z.a+i), ?_, ?_, ?_⟩
  · intro i p hp hp' he
    apply iter_safe (m:=m) (by omega) hv 8 (z.a+i) p hp hp'
    intro j hj
    rw [Nat.add_assoc z.a i j,Nat.add_assoc z.a i p,Nat.add_assoc z.a (i+p) j]
    exact he j hj
  · intro j hj
    have e := read_block v 0 (z.a+j) (by omega)
    rw [h₀,Nat.mul_zero,Nat.zero_add] at e
    exact e
  · intro j hj
    have e := read_block v d (z.s-61+j) (by omega)
    rw [h₁,show 256*d+(z.s-61+j)=z.a+(m-70+j) by omega] at e
    exact e

end Intermediate.Binary
