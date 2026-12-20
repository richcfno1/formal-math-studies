import Recursion

namespace HalfTurn
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y : V}

variable {c i : ℕ} {b w : Bool} {F : ℕ → Bool → V}

omit [DecidableEq V] in
theorem Ladder.eq_iff (L : Ladder E c w F) {i j : ℕ} {b d : Bool} (hi : i < c) (hj : j < c) :
    F i b = F j d ↔ i = j ∧ b = d :=
  ⟨L.inj hi hj, fun h => by rw [h.1,h.2]⟩

variable [Fintype V]

def takeF (F : ℕ → Bool → V) :=
  ((((univ.erase (F 0 false)).erase (F 1 false)).erase (F 2 false)).erase (F 1 true)).erase (F 2 true)

def takeB (G : ℕ → Bool → V) :=
  ((univ.erase (G 1 true)).erase (G 0 false)).erase (G 1 false)

theorem takeF_front (L : Ladder E c w F) (hc : 5 ≤ c) :
    Front F c 3 true ((takeF F).erase (F 3 true)) := by
  constructor
  · omega
  · omega
  · simp (disch:=omega) [takeF,L.eq_iff]
  · simp [takeF]
  · simp
  · simp (disch:=omega) [takeF,L.eq_iff]
  · simp [takeF]
  · simp [takeF]
  · intro j a z d
    simp (disch:=omega) [takeF,L.eq_iff]
    grind

theorem takeB_front (L : Ladder E c w F) (hc : 5 ≤ c) :
    Front F c 3 false (((takeB F).erase (F 2 false)).erase (F 3 false)) := by
  constructor
  · omega
  · omega
  · simp (disch:=omega) [takeB,L.eq_iff]
  · simp [takeB]
  · simp
  · simp (disch:=omega) [takeB,L.eq_iff]
  · simp [takeB]
  · simp [takeB]
  · intro j a z d
    simp (disch:=omega) [takeB,L.eq_iff]
    grind

theorem branchF (L : Ladder E c w F) (hc : 5 ≤ c)
    (hw : (c%4=1 ∧ w=true) ∨ (c%4=3 ∧ w=false)) :
    ¬ P E (F 2 false) (((univ.erase (F 0 false)).erase (F 1 false)).erase (F 2 false)) := by
  have fin : P E (F 3 true) ((takeF F).erase (F 3 true)) := by
    rw [front_value L (takeF_front L hc) (by rintro (_|_) <;> simp [takeF])]
    rcases hw with ⟨hw,rfl⟩|⟨hw,rfl⟩ <;> simp [takeF,Target] <;> omega
  have z : ¬ P E (F 2 true) (takeF F) := by
    intro h; apply (options (L.mid 2 true (by omega) (by omega))).mp h |>.1
    exact ⟨by simp (disch:=omega) [takeF,L.eq_iff],fin⟩
  intro h; apply (options (L.mid 2 false (by omega) (by omega))).mp h |>.2
  refine ⟨?_,?_⟩
  · simp (disch:=omega) [L.eq_iff]
  · change P E (F 1 true) _
    rw [forced (L.mid 1 true (by omega) (by omega))]
    · exact z
    · simp (disch:=omega) [L.eq_iff]
    · simp

theorem branchB (L : Ladder E c w F) (hc : 5 ≤ c) (ho : c%2=1) :
    ¬ P E (F 1 false) (takeB F) := by
  have z : ¬ P E (F 3 false) (((takeB F).erase (F 2 false)).erase (F 3 false)) := by
    rw [front_value L (takeB_front L hc) (by rintro (_|_) <;> simp [takeB])]
    simp (disch:=omega) [takeB,L.eq_iff,Target]
    grind
  intro h; apply (options (L.mid 1 false (by omega) (by omega))).mp h |>.1
  refine ⟨?_,?_⟩
  · simp (disch:=omega) [takeB,L.eq_iff]
  · rw [forced (L.mid 2 false (by omega) (by omega))]
    · exact z
    · simp (disch:=omega) [takeB,L.eq_iff]
    · simp [takeB]

theorem opening (L : Ladder E c w F) (hc : 5 ≤ c)
    (hw : (c%4=1 ∧ w=true) ∨ (c%4=3 ∧ w=false))
    {G : ℕ → Bool → V} {w' : Bool} (R : Ladder E c w' G)
    (h1 : G 1 true = F 0 false) (h2 : G 0 false = F 1 false) (h3 : G 1 false = F 0 true) :
    wins E (F 1 false) (univ.erase (F 0 false)) := by
  have z := branchB R hc (by omega)
  rw [takeB,h1,h2,h3] at z
  refine ⟨by simp (disch:=omega) [L.eq_iff],?_⟩
  rw [options (L.mid 1 false (by omega) (by omega))]
  exact ⟨fun y => branchF L hc hw y.2, fun y => z y.2⟩

theorem opening_three (L : Ladder E 3 false F) : wins E (F 1 false) (univ.erase (F 0 false)) := by
  have a := L.base true
  change Targets E (F 0 true) (F 1 true) (F 2 false) at a
  have d := L.last false
  change Targets E (F 2 false) (F 0 false) (F 1 true) at d
  have e := L.last true
  change Targets E (F 2 true) (F 0 true) (F 1 false) at e
  have f := L.mid 1 true (by decide) (by decide)
  change Targets E (F 1 true) (F 2 true) (F 0 false) at f
  refine ⟨by simp (disch:=decide) [L.eq_iff],?_⟩
  rw [options (L.mid 1 false (by decide) (by decide))]
  constructor
  · intro m
    apply (options d).mp m.2 |>.2
    refine ⟨by simp (disch:=decide) [L.eq_iff],?_⟩
    rw [forced f]
    · intro v; apply (options e).mp v |>.1
      exact ⟨by simp (disch:=decide) [L.eq_iff],terminal a (by simp) (by simp)⟩
    · simp (disch:=decide) [L.eq_iff]
    · simp
  · intro m
    apply (options a).mp m.2 |>.2
    refine ⟨by simp (disch:=decide) [L.eq_iff],?_⟩
    rw [reverse_forced d]
    · intro v; apply (options f).mp v |>.1
      exact ⟨by simp (disch:=decide) [L.eq_iff],terminal e (by simp) (by simp)⟩
    · simp
    · simp (disch:=decide) [L.eq_iff]

end
end HalfTurn
