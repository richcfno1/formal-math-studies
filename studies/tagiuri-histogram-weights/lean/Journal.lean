import Optimal

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

theorem one_pair (h : Full p 1) : (weights p).card=1 := by
  have l := length_full h
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp l
  have e : offset a = 0 := by
    have k := h.sum_eq
    change (a.1+(a.2+0))=(-1+(1+0)) at k
    unfold offset
    omega
  have w : weights [a] = {2} := by
    simp [weights,hist,expand,left,right,e]
  rw [w,card_singleton]

def maximum (q : ℕ) := if q=1 then 1 else rank q+1

theorem sharp (h : 1 ≤ q) :
    Full (design q) q ∧ (weights (design q)).card=maximum q ∧
    ∀ p, Full p q → (weights p).card ≤ maximum q := by
  refine ⟨full_design q,?_,?_⟩
  · by_cases e : q=1
    · subst q
      exact one_pair (full_design 1)
    · simpa [maximum,e] using optimal (q:=q) (by omega)
  · intro p hp
    by_cases e : q=1
    · subst q
      exact (one_pair hp).le
    · simpa [maximum,e,length_full hp] using upper p

abbrev Copy := List Pair × List ℤ

def admissible (q : ℕ) (c : Copy) : Prop :=
  1 ≤ c.1.length ∧ (endpoints c.1 ++ c.2).Perm (indices q)

def allowed (q : ℕ) (cs : List Copy) : Prop :=
  (∃ k, cs.length=2*k+1) ∧ ∀ c ∈ cs, admissible q c

def symbols (c : Copy) : List ℤ :=
  (expand c.1).flatMap (fun v => v.1 ++ c.2)

def allWeights (cs : List Copy) : Finset ℕ :=
  let xs := cs.flatMap symbols
  xs.toFinset.image (fun x => xs.count x)

def Conjecture25 : Prop :=
  ∀ f : ℕ → List Copy, (∀ q, 1 ≤ q → allowed q (f q)) →
    ∃ b, ∀ q, 1 ≤ q → (allWeights (f q)).card ≤ b

def family (q : ℕ) : List Copy := [(design q,[])]

theorem valid (hq : 1 ≤ q) : allowed q (family q) := by
  refine ⟨⟨0,rfl⟩,?_⟩
  intro c hc
  obtain rfl : c=(design q,[]) := by simpa [family] using hc
  have h := full_design q
  exact ⟨by simpa [length_full h] using hq,by simpa [Full] using h⟩

theorem flatten_hist (p : List Pair) (x : ℤ) :
    (symbols (p,[])).count x = hist p x := by
  simp only [symbols,hist,List.append_nil]
  generalize expand p = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.count_append,ih,List.map_cons,List.sum_cons]

theorem bridge (p : List Pair) : allWeights [(p,[])] = weights p := by
  ext i
  simp only [allWeights,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    mem_image,List.mem_toFinset,mem_weights,← List.count_pos_iff,flatten_hist]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx.ne',x,rfl⟩
  · rintro ⟨hi,x,rfl⟩
    exact ⟨x,Nat.pos_of_ne_zero hi,rfl⟩

theorem beyond (b n : ℕ) :
    ∃ q, n ≤ q ∧ 2 ≤ q ∧ b < (allWeights (family q)).card := by
  let q := tri b + n + 2
  have hq : 2 ≤ q := by unfold q; omega
  refine ⟨q,by unfold q; omega,hq,?_⟩
  rw [family,bridge,optimal hq]
  exact Nat.lt_succ_of_le (le_rank.mpr (by unfold q; omega))

theorem journal : ¬ Conjecture25 := by
  intro h
  obtain ⟨b,hb⟩ := h family (fun _ => valid)
  obtain ⟨q,_,hq,e⟩ := beyond b 0
  exact e.not_ge (hb q (by omega))

end
end Tagiuri
