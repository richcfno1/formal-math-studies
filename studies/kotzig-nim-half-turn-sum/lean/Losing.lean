import Opening

namespace HalfTurn
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y : V}

variable {c i : ℕ} {b w : Bool} {F : ℕ → Bool → V}

variable [Fintype V]

theorem bad_forward (L : Ladder E c w F) (hc : 5 ≤ c) (ho : c%2=1) :
    ¬ P E (F 3 false)
      ((((univ.erase (F 0 false)).erase (F 1 false)).erase (F 2 false)).erase (F 3 false)) := by
  have h : Front F c 3 false
      ((((univ.erase (F 0 false)).erase (F 1 false)).erase (F 2 false)).erase (F 3 false)) := by
    constructor
    · omega
    · omega
    · simp (disch:=omega) [L.eq_iff]
    · simp
    · simp
    · simp (disch:=omega) [L.eq_iff]
    · simp
    · simp
    · intro j a z d
      simp (disch:=omega) [L.eq_iff]
      grind
  rw [alternating L h]
  · omega
  · simp (disch:=omega) [L.eq_iff]; omega

theorem bad_opening (L : Ladder E c w F) (hc : 5 ≤ c)
    (hw : (c%4=1 ∧ w=false) ∨ (c%4=3 ∧ w=true)) :
    ¬ wins E (F 1 false) (univ.erase (F 0 false)) := by
  have fin : ¬ P E (F 3 true) ((takeF F).erase (F 3 true)) := by
    rw [front_value L (takeF_front L hc) (by rintro (_|_) <;> simp [takeF])]
    rcases hw with ⟨hw,rfl⟩|⟨hw,rfl⟩ <;> simp [takeF,Target] <;> omega
  have z : P E (F 2 true) (takeF F) := by
    rw [forced (L.mid 2 true (by omega) (by omega))]
    · exact fin
    · simp (disch:=omega) [takeF,L.eq_iff]
    · simp [takeF]
  intro m; apply (options (L.mid 1 false (by omega) (by omega))).mp m.2 |>.1
  refine ⟨by simp (disch:=omega) [L.eq_iff],?_⟩
  change P E (F 2 false) _
  rw [options (L.mid 2 false (by omega) (by omega))]
  refine ⟨fun y => bad_forward L hc (by omega) y.2,?_⟩
  intro y
  apply (options (L.mid 1 true (by omega) (by omega))).mp y.2 |>.1
  exact ⟨by simp (disch:=omega) [L.eq_iff],z⟩

theorem bad_three (L : Ladder E 3 true F) :
    ¬ wins E (F 1 false) (univ.erase (F 0 false)) := by
  have a := L.base true
  change Targets E (F 0 true) (F 1 true) (F 2 true) at a
  have d := L.last false
  change Targets E (F 2 false) (F 0 true) (F 1 true) at d
  have e := L.last true
  change Targets E (F 2 true) (F 0 false) (F 1 false) at e
  have f := L.mid 1 true (by decide) (by decide)
  change Targets E (F 1 true) (F 2 true) (F 0 false) at f
  intro m; apply (options (L.mid 1 false (by decide) (by decide))).mp m.2 |>.1
  refine ⟨by simp (disch:=decide) [L.eq_iff],?_⟩
  change P E (F 2 false) _
  rw [options d]
  constructor
  · intro v; apply (options a).mp v.2 |>.2
    exact ⟨by simp (disch:=decide) [L.eq_iff],terminal e (by simp) (by simp)⟩
  · intro v; apply (options f).mp v.2 |>.1
    exact ⟨by simp (disch:=decide) [L.eq_iff],terminal e (by simp) (by simp)⟩

end
end HalfTurn
