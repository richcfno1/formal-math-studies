import Probes

namespace DiskMetric

variable {B C : ℕ} {l k : List ℕ}

theorem all_seen (h : ∀ x ∈ digits l, x < B) :
    visible B (digits l).reverse = (digits l).reverse := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact decide_eq_true (h x (List.mem_reverse.mp hx))

theorem tail_equal (hl : Positive l) (hk : Positive k)
    (ha : cap l ≤ B) (hb : cap k ≤ B) (hn : l.length = k.length)
    (he : visible B (digits l).reverse = visible B (digits k).reverse) : l = k := by
  cases l with
  | nil => simpa using hn.symm
  | cons w l =>
    cases k with
    | nil => simp at hn
    | cons v k =>
      have hn' : l.length = k.length := by simpa using hn
      cases l with
      | nil =>
        have hk' : k = [] := by simpa using hn'.symm
        subst k
        simp [visible,digits,digit,cap,List.filter_cons] at he
        simp [cap] at ha hb
        split_ifs at he <;> simp_all
        omega
      | cons x l =>
        cases k with
        | nil => simp at hn'
        | cons y k =>
          have hs (a b : ℕ) (t : List ℕ) (hp : Positive (a::b::t)) (hc : cap (a::b::t) ≤ B) :
              visible B (digits (a::b::t)).reverse = (digits (a::b::t)).reverse := by
            have hz : 0 < cap (b::t) := by
              have := (weights (weights hp).2).1
              rw [cap]
              omega
            apply all_seen
            intro q hq
            rw [cap] at hc
            rw [digits] at hq
            rcases List.mem_cons.mp hq with rfl | hq
            · unfold digit
              omega
            · have := capacity_bound _ _ hq
              omega
          rw [hs _ _ _ hl ha,hs _ _ _ hk hb] at he
          exact digits_injective (List.reverse_injective he)

theorem known_length (hl : Positive l) (hk : Positive k)
    (hc : cap l = cap k) (hn : l.length = k.length)
    (hb : B ≤ cap l) (hp : cap l ≤ 2*B+2) (ht : sameTests B l k) : l = k := by
  by_cases hs : cap l ≤ 2*B
  · exact recovery hl hk hc hb hs ht
  have he := (distinguish hl hk hb (by omega)).mp ht
  cases l with
  | nil => simpa using hn.symm
  | cons w l =>
    cases k with
    | nil => simp at hn
    | cons v k =>
      obtain ⟨hw,hl'⟩ := weights hl
      obtain ⟨hv,hk'⟩ := weights hk
      rw [cap,cap] at hc
      rw [cap] at hp hs
      have ha : ¬ digit w l < B := by unfold digit; omega
      have hd : ¬ digit v k < B := by unfold digit; omega
      rw [digits,digits,List.reverse_cons,List.reverse_cons] at he
      simp [visible,ha,hd] at he
      have het := tail_equal (B := B) hl' hk' (by omega) (by omega) (by simpa using hn)
        (by simpa [visible] using he)
      subst k
      rw [show w = v by omega]

theorem fixed_collision (hb : 0 < B) (hc : 2*B+2 < C) :
    ∃ l k, Positive l ∧ Positive k ∧ cap l = C ∧ cap k = C ∧ l.length = 2 ∧ k.length = 2 ∧
      l ≠ k ∧ (∀ d : ℕ, d < B → ties l (C-d) = ties k (C-d)) ∧
      ties l (C-B) = ties k (C-B) + 2 := by
  let u := C - 2*B
  have hu : 2 < u := by omega
  have ha : cap [u,B] = C := by simp [cap]; omega
  have hk : cap [u-2,B+1] = C := by simp [cap]; omega
  refine ⟨[u,B],[u-2,B+1],?_,?_,ha,hk,rfl,rfl,by simp,?_,?_⟩
  · simp [Positive,show 0 < u by omega,hb]
  · simp [Positive,show 0 < u-2 by omega]
  · intro d hd
    rw [spectrum,spectrum,ha,hk,show (C:ℤ) - ((C-d:ℕ):ℤ) = d by omega]
    simp only [digits,digit,cap,add_zero]
    rw [before_head _ (by omega),before_head _ (by omega),
      before_head _ (by omega),before_head _ (by omega)]
  · rw [spectrum,spectrum,ha,hk,show (C:ℤ) - ((C-B:ℕ):ℤ) = B by omega]
    simp only [digits,digit,cap,add_zero]
    rw [before_head _ (by omega),jump hb (by simp [Positive]),
      before_head _ (by omega),before_head _ (by omega)]

theorem fixed_threshold (hb : 0 < B) (hbc : B ≤ C) :
    (∀ l k, Positive l → Positive k → cap l = C → cap k = C → l.length = k.length →
      sameTests B l k → l = k) ↔ C ≤ 2*B+2 := by
  constructor
  · intro hi
    by_contra h
    obtain ⟨l,k,hl,hk,ha,he,h₁,h₂,hn,hs,_⟩ := fixed_collision hb (lt_of_not_ge h)
    apply hn
    refine hi _ _ hl hk ha he (h₁.trans h₂.symm) ?_
    intro d _ hd
    rw [ha,he,hs d hd]
  · intro h l k hl hk ha he hn
    exact known_length hl hk (ha.trans he.symm) hn (by omega) (by omega)

end DiskMetric
