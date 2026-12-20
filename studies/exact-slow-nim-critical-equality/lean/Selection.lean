import Encoding

namespace Critical
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {X : H} {S : D} {a b h z m u : ℕ}

def fits (z : ℕ) : ℕ → ℕ → Bool
  | 0,t => t==0
  | h+1,t => decide (t/16^(h+1) ≤ freq z (h+1)) && fits z h (t%16^(h+1))

theorem realize (e : fits (code X) h u=true) :
    ∃ S : D, (∀ i∈S, 0<X i ∧ X i≤h) ∧ part X S=u := by
  induction h generalizing u with
  | zero =>
    simp [fits] at e
    exact ⟨∅,by simp [part,e]⟩
  | succ h ih =>
    rw [fits,Bool.and_eq_true,decide_eq_true_eq,(read_fields X _).2] at e
    obtain ⟨A,g,f⟩ := ih e.2
    obtain ⟨B,t,p⟩ := exists_subset_card_eq e.1
    have b : ∀ i∈B, X i=h+1 := fun i q => (mem_filter.mp (t q)).2
    have l : Disjoint A B := by
      rw [disjoint_left]
      intro i r q
      have := b i q
      have := g i r
      omega
    refine ⟨A∪B,?_,?_⟩
    · intro i r
      rcases mem_union.mp r with s|s
      · exact ⟨(g i s).1,Nat.le.step (g i s).2⟩
      rw [b i s]
      omega
    have q : part X (A∪B) = part X A + part X B := sum_union l
    rw [q,f,one_level b,p,mul_comm, Nat.mod_add_div]

def legalKey (z u : ℕ) := u%15 == 9 && fits z 11 u
theorem key_legal (e : legalKey (code X) u=true) :
    ∃ S : D, Legal 9 X S ∧ target (code X) u=code (after X S) := by
  rw [legalKey,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨S,h,rfl⟩ := realize e.2
  rw [parts] at e
  have q : ∀ i∈S, 0<X i := fun i t => (h i t).1
  exact ⟨S,⟨by decide,e.1,q⟩,target_code q⟩

def choices (z : ℕ) : ℕ → ℕ → List ℕ
  | 0,k => if k=0 then [0] else []
  | h+1,k =>
    if k=0 then [0]
    else
      let base := k-low z (h+1)
      let lim := min k (freq z (h+1))
      (List.range (lim+1-base)).flatMap fun j =>
        let d := base+j
        (choices z h (k-d)).map (fun u => u+d*16^(h+1))

theorem choices_complete (e : ∀ i∈S, 0<X i ∧ X i≤h) :
    part X S ∈ choices (code X) h S.card := by
  induction h generalizing S with
  | zero =>
    have t : S=∅ := eq_empty_iff_forall_notMem.mpr fun i m => by
      have := e i m
      omega
    simp [t,part,choices]
  | succ h ih =>
    rw [choices]
    by_cases t : S.card=0
    · simp [card_eq_zero.mp t,part]
    rw [ite_eq_right t]
    let B := S.filter fun i => X i=h+1
    let A := S.filter fun i => ¬ X i=h+1
    have g : ∀ i∈A, 0<X i ∧ X i≤h := by
      intro i q
      obtain ⟨m,p⟩ := mem_filter.mp q
      have := e i m
      omega
    have f : B ⊆ level X (h+1) :=
      fun i q => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp q).2⟩
    have j : A ⊆ lows X (h+1) :=
      fun i q => mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_le (g i q).2⟩
    have s : B.card+A.card=S.card := card_filter_add_card_filter_not _
    have ub : B.card ≤ freq (code X) (h+1) := by
      rw [(read_fields X _).2]
      exact card_le_card f
    have lb : A.card ≤ low (code X) (h+1) := by
      rw [read_low]
      exact card_le_card j
    let base := S.card-low (code X) (h+1)
    have step : base+(B.card-base)=B.card := by unfold base; omega
    refine List.mem_flatMap.mpr ⟨B.card-base,List.mem_range.mpr (by unfold base; omega),?_⟩
    dsimp only
    rw [show S.card-low (code X) (h+1)=base by rfl,step,show S.card-B.card=A.card by omega]
    refine List.mem_map.mpr ⟨_,ih g,?_⟩
    have q : part X B + part X A = part X S :=
      sum_filter_add_sum_filter_not S (fun i => X i=h+1) (fun i => 16^X i)
    rw [one_level (X:=X) (a:=h+1) (S:=B) (fun _ m => (mem_filter.mp m).2)] at q
    rw [add_comm,q]

def firsts (z : ℕ) := (choices z 11 9).map (target z)
theorem first_complete (e : Legal 9 X S) (f : ∀ i, X i≤11) :
    code (after X S) ∈ firsts (code X) := by
  refine List.mem_map.mpr ⟨part X S,?_,target_code e.2.2⟩
  rw [← e.2.1]
  exact choices_complete (fun i m => ⟨e.2.2 i m,f i⟩)

end
end Critical
