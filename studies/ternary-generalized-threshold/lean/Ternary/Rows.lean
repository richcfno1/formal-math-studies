import Ternary.Windows

namespace Ternary

def denominator (l : Nat) := l - l/30000

def stride (l : Nat) := 27000 + 3*(l/30000)

theorem spacing {l : Nat} (h : 10000000 ≤ l) : 328*stride l ≤ l := by
  unfold stride
  omega

/-- A common translate by a multiple of l places all 328 windows at forks. -/
theorem row {w : Word} {l : Nat} (hl : 10000000 ≤ l) (safe : Safe w l (denominator l))
    (site : Nat → Nat) (hs : ∀ i < 328, site i ≤ 4*l) :
    ∃ base ≤ 26568*l, ∀ i < 328, ∃ s, Has w (base + site i) s := by
  apply Classical.byContradiction
  intro bad
  have hd : ∀ j : Fin (26568+1), ∃ i : Nat, ∃ f : Letter → Letter, i < 328 ∧
      ∀ k < 26999, w (j.val*l + site i + k + 1) = f (w (j.val*l + site i + k)) := by
    intro j
    have hj : j.val*l ≤ 26568*l := Nat.mul_le_mul_right _ (by omega)
    have hh : ∃ i < 328, ¬ ∃ s, Has w (j.val*l + site i) s := by
      apply Classical.byContradiction
      intro nh
      apply bad
      refine ⟨j.val*l,hj,?_⟩
      intro i hi
      exact Classical.byContradiction (fun h => nh ⟨i,hi,h⟩)
    obtain ⟨i,hi,hn⟩ := hh
    obtain ⟨f,hf⟩ := deterministic hn
    exact ⟨i,f,hi,hf⟩
  obtain ⟨i,hi⟩ := Classical.skolem.mp hd
  obtain ⟨f,hf⟩ := Classical.skolem.mp hi
  let c := fun j => pack (w (j.val*l + site (i j))) (f j 0) (f j 1) (f j 2)
  have hc : ∀ j, c j < 81 := fun _ => pack_lt _ _ _ _
  let g := fun j => 81*(i j) + c j
  have hg : ∀ j, g j < 26568 := by
    intro j
    have := (hf j).1
    have := hc j
    unfold g
    omega
  obtain ⟨a,b,hab,eq⟩ := repeatIndex g hg
  have ha := hc a
  have hb := hc b
  unfold g at eq
  have hslt : i a = i b := by omega
  have same : c a = c b := by omega
  have hit := deterministicMatch (hf a).2 (hf b).2 same
  have h1 : a.val*l+l ≤ b.val*l := by
    have h := Nat.mul_le_mul_right l (show a.val+1 ≤ b.val from hab)
    rwa [Nat.add_mul, Nat.one_mul] at h
  have h2 : b.val*l ≤ 26568*l := Nat.mul_le_mul_right _ (by omega)
  have h3 := hs (i b) (hf b).1
  have h4 : 26568*l < denominator l * 27000 := by unfold denominator; omega
  exact safe _ _ _ (by rw [hslt]; omega) (by omega) (by rw [hslt]; omega) hit

/-- Consecutive slots ascend through layers 1,2,3,0 and repeat. -/
def slot (l n : Nat) := ((n+1)%4)*l + n*stride l

theorem slot_le {l i : Nat} (hl : 10000000 ≤ l) (hi : i < 328) : slot l i ≤ 4*l := by
  have hh := Nat.mul_le_mul_right l (show (i+1)%4 ≤ 3 by omega)
  have hs := Nat.mul_le_mul_right (stride l) (show i ≤ 328 by omega)
  have := spacing hl
  unfold slot
  omega

theorem offsets (l a : Nat) :
    slot l (4*a) = l + (4*a)*stride l ∧
    slot l (4*a+1) = 2*l + (4*a)*stride l + stride l ∧
    slot l (4*a+2) = 3*l + (4*a)*stride l + 2*stride l ∧
    slot l (4*a+3) = (4*a)*stride l + 3*stride l := by
  have h1 : (4*a+1)%4 = 1 := by omega
  have h2 : (4*a+1+1)%4 = 2 := by omega
  have h3 : (4*a+2+1)%4 = 3 := by omega
  have h4 : (4*a+3+1)%4 = 0 := by omega
  unfold slot
  rw [h1,h2,h3,h4]
  simp [Nat.add_mul,Nat.add_assoc]

end Ternary
