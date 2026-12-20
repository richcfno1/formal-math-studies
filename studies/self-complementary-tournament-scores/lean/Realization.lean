import Tournament

namespace Score
noncomputable section
open Finset
open scoped Classical

theorem smallest (s : List ℕ) (j : ℕ) (hj : j ≤ s.length) :
    (s.take j).sum = ∑ i ∈ range j, s[i]! := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,← ih (by omega),List.take_add_one,List.sum_append,
      List.getElem?_eq_getElem (by omega),getElem!_pos s j (by omega)]
    simp

def data (s : List ℕ) {n : ℕ} (i : Fin n) := s[i.val]!

theorem initial {s : List ℕ} {n : ℕ} (hs : s.length=n) {j : ℕ} (hj : j ≤ n) :
    ∃ U : Finset (Fin n), U.card=j ∧ ∑ i ∈ U, data s i = (s.take j).sum := by
  let f : Fin j ↪ Fin n := ⟨fun i => ⟨i,by omega⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)⟩
  refine ⟨univ.map f,by simp,?_⟩
  rw [sum_map,smallest _ _ (by omega),sum_range]
  rfl

theorem sorted_min {s : List ℕ} {n : ℕ} (hs : s.length=n)
    (sorted : s.Pairwise (· ≤ ·)) (U : Finset (Fin n)) :
    (s.take U.card).sum ≤ ∑ i ∈ U, data s i := by
  have c : U.card ≤ n := by simpa using card_le_univ U
  let f := U.orderEmbOfFin rfl
  have h (i : Fin U.card) : i.val ≤ (f i).val := by
    obtain ⟨k,hk⟩ := i
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have p : f ⟨k,by omega⟩ < f ⟨k+1,hk⟩ := f.strictMono (show (⟨k,_⟩ : Fin U.card) < _ from
        Nat.lt_succ_self k)
      have q := ih (by omega)
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt q p)
  have eq : ∑ i ∈ U, data s i = ∑ i : Fin U.card, data s (f i) := by
    have v := sum_map univ f.toEmbedding (data s)
    rw [show univ.map f.toEmbedding = U from U.map_orderEmbOfFin_univ rfl] at v
    exact v
  rw [smallest _ _ (by omega),sum_range,eq]
  apply sum_le_sum
  intro i _
  unfold data
  rcases (h i).eq_or_lt with e|p
  · rw [e]
  · rw [getElem!_pos s i.val (by omega),getElem!_pos s (f i).val (by omega)]
    exact List.pairwise_iff_getElem.mp sorted _ _ _ _ p

def Actual (strict : Prop) (n : ℕ) (s : List ℕ) :=
  s.length = n ∧ s.Pairwise (· ≤ ·) ∧
    (∀ i : ℕ, i < n/2 → s[i]! + s[n-1-i]! = n-1) ∧
    ∃ T : Tournament n, (∀ i, T.wins i = data s i) ∧ (strict → T.strong)

theorem scores_iff (strict : Prop) (n : ℕ) (s : List ℕ) :
    Scores strict n s ↔ Actual strict n s := by
  constructor
  · rintro ⟨len,pair,total,pref,sym⟩
    have hsum : ∑ i : Fin n, data s i = n.choose 2 := by
      have q := smallest s n (by omega)
      rw [List.take_of_length_le (by omega),sum_range,total] at q
      exact q.symm
    have all (U : Finset (Fin n)) (hp : 0 < U.card) (hlt : U.card < n) :
        (if strict then U.card.choose 2 < ∑ i ∈ U, data s i else
          U.card.choose 2 ≤ ∑ i ∈ U, data s i) := by
      have q := pref _ hp hlt
      have z := sorted_min len pair U
      by_cases st : strict <;> simp only [st,ite_true,ite_false] at q ⊢ <;> omega
    have weak (U : Finset (Fin n)) : U.card.choose 2 ≤ ∑ i ∈ U, data s i := by
      have h : U.card ≤ n := by simpa using card_le_univ U
      by_cases hz : U.card=0
      · simp [hz]
      rcases h.eq_or_lt with e | l
      · have : U=univ := eq_univ_of_card U (by simpa using e)
        rw [e,this,hsum]
      have t := all U (by omega) l
      split at t <;> omega
    obtain ⟨T,ht⟩ := realize (fun i : Fin n => data s i) hsum weak
    refine ⟨len,pair,sym,T,ht,?_⟩
    intro st U hp hlt
    apply (cut T U).2.mp
    simpa [ht,st] using all U hp hlt
  · rintro ⟨len,pair,sym,T,ht,str⟩
    refine ⟨len,pair,?_,?_,sym⟩
    · have z := score_sum T
      simp_rw [ht] at z
      have q := smallest s n (by omega)
      rw [List.take_of_length_le (by omega),sum_range] at q
      exact q.trans z
    · intro j hp hlt
      obtain ⟨U,c,a⟩ := initial len hlt.le
      have z : ∑ i ∈ U, T.wins i = (s.take j).sum := by simp_rw [ht]; exact a
      rw [← z,← c]
      split
      · rename_i st
        exact (cut T U).2.mpr (str st U (by omega) (by omega))
      exact (cut T U).1

end
end Score
