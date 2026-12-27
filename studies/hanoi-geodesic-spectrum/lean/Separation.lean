import Coefficients

namespace DiskMetric

variable {a b B : ℕ} {l k : List ℕ} {d : ℤ}

theorem early (ha : 0 < a) (hl : ∀ x ∈ l, a < x) (hk : ∀ x ∈ k, a < x) :
    SplitAt (mass (a::l)) (mass k) a := by
  constructor
  · intro e he
    rw [before_head _ he,before_all (l := l) (fun x hx => by have := hl x hx; omega),
      before_all (l := k) (fun x hx => by have := hk x hx; omega)]
  · right
    rw [onset ha hl,before_all (l := k) (fun x hx => by have := hk x hx; omega)]
    simp [atom,ha.ne']

theorem swap_split (h : SplitAt (mass l) (mass k) d) : SplitAt (mass k) (mass l) d :=
  ⟨fun e he => (h.1 e he).symm,h.2.symm⟩

theorem separate (hl : Rising l) (hk : Rising k)
    (pl : Positive l) (pk : Positive k)
    (bl : ∀ x ∈ l, x < B) (bk : ∀ x ∈ k, x < B) (hne : l ≠ k) :
    ∃ a : ℕ, 0 < a ∧ a < B ∧ SplitAt (mass l) (mass k) a := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => exact False.elim (hne rfl)
    | cons b k =>
      have hb := pk b List.mem_cons_self
      exact ⟨b,hb,bk _ List.mem_cons_self,swap_split (early hb
        (List.pairwise_cons.mp hk).1 (by simp))⟩
  | cons a l ih =>
    have ha := pl a List.mem_cons_self
    have hal := bl a List.mem_cons_self
    obtain ⟨hl₁,hl₂⟩ := List.pairwise_cons.mp hl
    cases k with
    | nil => exact ⟨a,ha,hal,early ha hl₁ (by simp)⟩
    | cons b k =>
      have hb := pk b List.mem_cons_self
      obtain ⟨hk₁,hk₂⟩ := List.pairwise_cons.mp hk
      rcases lt_trichotomy a b with h | rfl | h
      · refine ⟨a,ha,hal,early ha hl₁ ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h'
        · exact h
        · exact h.trans (hk₁ x h')
      · obtain ⟨m,hp,hm,hs⟩ := ih hl₂ hk₂
          (fun x hx => pl x (List.mem_cons_of_mem _ hx))
          (fun x hx => pk x (List.mem_cons_of_mem _ hx))
          (fun x hx => bl x (List.mem_cons_of_mem _ hx))
          (fun x hx => bk x (List.mem_cons_of_mem _ hx))
          (fun he => hne (congrArg (List.cons a) he))
        refine ⟨m,hp,hm,?_⟩
        rw [mass_step,mass_step]
        exact layer_split ha (layer_split ha hs)
      · refine ⟨b,hb,bk _ List.mem_cons_self,swap_split (early hb hk₁ ?_)⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h'
        · exact h
        · exact h.trans (hl₁ x h')

theorem first_disagreement (hl : Rising l) (hk : Rising k) (pl : Positive l) (pk : Positive k)
    (hne : visible B l ≠ visible B k) :
    ∃ a : ℕ, 0 < a ∧ a < B ∧ SplitAt (mass l) (mass k) a := by
  have clean (s : List ℕ) (hs : Rising s) (ps : Positive s) :
      Rising (visible B s) ∧ Positive (visible B s) ∧ ∀ x ∈ visible B s, x < B :=
    ⟨List.Pairwise.filter _ hs, fun x hx => ps x (List.mem_filter.mp hx).1,
      fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2⟩
  obtain ⟨sl,tl,ul⟩ := clean l hl pl
  obtain ⟨sk,tk,uk⟩ := clean k hk pk
  obtain ⟨m,hp,hm,hs⟩ := separate sl sk tl tk ul uk hne
  refine ⟨m,hp,hm,?_,?_⟩
  · intro e he
    rw [cutoff l (B := B) (by omega),cutoff k (B := B) (by omega)]
    exact hs.1 e he
  · rw [cutoff l (B := B) (by omega),cutoff k (B := B) (by omega)]
    exact hs.2

theorem visible_iff (hl : Rising l) (hk : Rising k) (pl : Positive l) (pk : Positive k) :
    (∀ a : ℕ, 0 < a → a < B → mass l a % 3 = mass k a % 3) ↔ visible B l = visible B k := by
  constructor
  · intro ht
    by_contra hne
    obtain ⟨a,ha,hb,hs⟩ := first_disagreement hl hk pl pk hne
    have := ht a ha hb
    have := hs.2
    omega
  · intro he a _ ha
    rw [cutoff l (B := B) (by omega),cutoff k (B := B) (by omega),he]

end DiskMetric
