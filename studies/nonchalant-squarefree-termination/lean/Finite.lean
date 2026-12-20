import CheckSF
import Coding
namespace Nonchalant
open List
variable {n : Nat} {β γ : Type} [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ]

def allN (p : Fin n → Bool) := (finRange n).all p

theorem allN_spec (p : Fin n → Bool) : allN p = true ↔ ∀ i, p i=true := by
  simp [allN,all_eq_true,mem_finRange]

def markB (c : Fin n → List β) (f : Fin n → γ) (T : Fin n → Nat) :=
  allN fun i => decide (0<T i) &&
    allN fun j => decide (T i ≤ (c j).length) &&
      ((!(c i).isPrefixOf (c j)) || i==j) &&
      allN fun k => (range (c j).length).all fun d =>
        ((!(((c j).drop d ++ c k).take (T i) == (c i).take (T i))) || (d==0 && f j==f i))

theorem markB_spec (c : Fin n → List β) (f : Fin n → γ) (T : Fin n → Nat)
    (h : markB c f T=true) : Markers c f T ∧ PrefixCode c := by
  simp only [markB,allN_spec,all_eq_true,mem_range,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨⟨fun i => (h i).1,fun i j => ((h i).2 j).1.1,?_⟩,?_⟩
  · intro i j k d lt e
    exact (((h i).2 j).2 k d lt).resolve_left (fun a => a (beq_iff_eq.mpr e))
  · intro i j p
    exact (((h i).2 j).1.2).resolve_left (fun a => a (isPrefixOf_iff_prefix.mpr p))

def lengthsB (c : Fin n → List β) (A B : Fin n → Nat) :=
  allN fun i => decide (A i+B i≤(c i).length+1) &&
    allN fun j => allN fun k => decide ((c i).length≤(c j).length+(c k).length)

theorem checked (c : Fin n → List β) (f : Fin n → γ) (A B : Fin n → Nat)
    (l : lengthsB c A B=true) (p : markB c f A=true)
    (s : markB (flipCode c) f B=true) : Coding c f A B := by
  simp only [lengthsB,allN_spec,Bool.and_eq_true,decide_eq_true_eq] at l
  obtain ⟨x,y⟩ := markB_spec _ _ _ p
  obtain ⟨u,v⟩ := markB_spec _ _ _ s
  exact ⟨fun i => (l i).2,y,v,x,u,fun i => (l i).1⟩

def testSmall (c : Fin n → List β) :=
  allN fun a => freeB (c a) &&
    allN fun b => (a==b) || (freeB (c a++c b) &&
      allN fun d => (b==d) || freeB (c a++c b++c d))

omit [BEq β] [LawfulBEq β] in
theorem SF.different {a b : β} (f : SF [a,b]) : a≠b := by
  intro e;subst b
  exact f [a] (by simp) ⟨[],[],rfl⟩

theorem testSmall_spec {c : Fin n → List β} (h : testSmall c=true)
    {w : List (Fin n)} (s : SF w) : Local c w := by
  simp only [testSmall,allN_spec,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,free_spec] at h
  intro z inf cap
  have g := s.part inf
  cases z with
  | nil =>
    rw [flatMap_nil]
    intro x nx hx
    have t := hx.length_le
    cases x <;> simp_all
  | cons a z =>
    cases z with
    | nil => simpa using (h a).1
    | cons b z =>
      have u : a≠b := SF.different (g.part ⟨[],z,rfl⟩)
      have f := ((h a).2 b).resolve_left u
      cases z with
      | nil => simpa using f.1
      | cons d z =>
        have v : b≠d := SF.different (g.part ⟨[a],z,rfl⟩)
        have q : z=[] := by simp at cap;simpa using cap
        subst z
        simpa [append_assoc] using (f.2 d).resolve_left v

theorem substitution {c : Fin n → List β} {A B : Fin n → Nat}
    (code : Coding c id A B) (localCheck : testSmall c=true) {w : List (Fin n)}
    (s : SF w) : SF (w.flatMap c) := code.lift (by simpa) (testSmall_spec localCheck s)
end Nonchalant
