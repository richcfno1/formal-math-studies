import Barriers
import Tightening

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Bank
variable {R : Bank ι}
namespace Tube
variable (T : R.Tube) {p q : ι → ℝ} {i j : ι} {x y : ℝ}

theorem coupled {w v : List ℝ} (hw : T.Program p w) (hp : R.regular p)
    (hx : R.seated x p) (ha : T.ahead p x q y) (hv : T.done (R.run q v)) :
    Traces x w y v := by
  induction hw generalizing x q y v with
  | stop => exact .empty
  | @rise s k w h hm _ ih =>
    obtain ⟨hq,hy⟩ := (ha k).1 h
    obtain ⟨u,a,v,rfl,he⟩ := T.force_up hq hv
    rw [R.append,R.cons] at hv
    exact .block (.inl ⟨hy,T.above hx h,he⟩) (ih (R.step_regular hp _) (R.seat _ _)
      (T.past_up hp h hm he _) hv)
  | @fall s k w h hm _ ih =>
    obtain ⟨hq,hy⟩ := (ha k).2 h
    obtain ⟨u,a,v,rfl,he⟩ := T.force_down hq hv
    rw [R.append,R.cons] at hv
    exact .block (.inr ⟨he,T.below hx h,hy⟩) (ih (R.step_regular hp _) (R.seat _ _)
      (T.past_down hp h hm he _) hv)

theorem compulsory {w v : List ℝ} (hw : T.Program p w) (hp : R.regular p)
    (hx : R.seated x p) (hv : T.done (R.run p v)) : Traces x w x v :=
  T.coupled hw hp hx (T.equal p x) hv
end Tube

theorem writable [Fintype ι] {p l u : ι → ℝ} (hp : R.regular p) :
    R.consistent l u ↔ ∃ w : List ℝ, w.length ≤ Fintype.card ι ∧ l ≤ R.run p w ∧
      R.run p w ≤ u := by
  constructor
  · intro h
    obtain ⟨w,hw,hk⟩ := (R.tighten h).produce hp
    exact ⟨w,hk,(R.tighten_iff h (R.run_regular hp w)).mp ((R.tighten h).writes hw)⟩
  · rintro ⟨w,_,hl,hu⟩
    exact R.necessity (R.run_regular hp w) hl hu

end Bank

namespace Traces
variable {x y : ℝ} {w v : List ℝ}

theorem count (h : Traces x w y v) : w.length ≤ v.length := by
  induction h with
  | empty => simp
  | block _ _ ih => simp; omega

theorem confined {l u : ℝ} (h : Traces x w y v) (hy : y ∈ Set.Icc l u)
    (hv : ∀ a ∈ v, a ∈ Set.Icc l u) : ∀ z ∈ w, z ∈ Set.Icc l u := by
  induction h with
  | empty => simp
  | @block x z zs y a p q he _ ih =>
    have ha := hv a (by simp)
    have hz : z ∈ Set.Icc l u := by
      rw [Set.mem_Icc] at ha hy ⊢
      rcases he with h|h <;> constructor <;> linarith
    simpa only [List.forall_mem_cons] using And.intro hz
      (ih ha (fun b hb => hv b (by simp [hb])))

theorem peel {z : ℝ} (h : Traces x (z::w) y v) (hl : (z::w).length = v.length) :
    ∃ a q, v = a::q ∧ ((y ≤ x ∧ x < z ∧ z ≤ a) ∨ (a ≤ z ∧ z < x ∧ x ≤ y)) ∧
      Traces z w a q := by
  cases h with
  | @block _ _ _ _ a p q he ht =>
    have hc := ht.count
    simp only [List.length_cons,List.length_append] at hl
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨a,q,by rw [hp]; rfl,he,ht⟩

theorem equal_length (h : Traces x w y v) (hl : w.length = v.length) (hxy : x = y)
    (hm : Traces y v x w) : w = v := by
  induction h with
  | empty =>
    simp at hl
    exact (List.length_eq_zero_iff.mp hl.symm).symm
  | @block x z zs y a p q he ht ih =>
    have hc := ht.count
    simp only [List.length_cons,List.length_append] at hl
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p y
    simp only [List.nil_append] at hm ⊢
    obtain ⟨b,s,heq,he',ht'⟩ := peel hm (by simpa using hl.symm)
    obtain ⟨rfl,rfl⟩ := List.cons.inj heq
    have hab : z = a := by rcases he with h|h <;> rcases he' with h'|h' <;> linarith
    exact congrArg₂ List.cons hab (ih (by omega) hab ht')

end Traces
end Memory
