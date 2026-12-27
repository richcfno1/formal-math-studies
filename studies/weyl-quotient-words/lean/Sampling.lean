import Barriers

/-! Sharp query counts and rigidity of shortest realizations of a zero pattern. -/
namespace WeylWalk
open Step Finset

variable {p N s k i : ℕ} {w v : Word} {T E : Finset ℕ}

def hold (i : ℕ) : ℕ → Word
  | 0 => []
  | k+1 => (if i = 0 then [U,D] else [D,U]) ++ hold i k

theorem hold_data (hp : p.Prime) (hi : i < p) (k : ℕ) :
    Alive p 0 (hold i k) i ∧ net (hold i k) = 0 ∧ (hold i k).length = 2*k := by
  induction k with
  | zero => simp [hold,Alive,gain,hp.not_dvd_one,net]
  | succ k ih =>
    rw [hold,alive_append hp,net_append,List.length_append]
    rcases Nat.eq_zero_or_pos i with h|h
    · subst i
      simp [alive_cons hp,weight,next,net,delta,target,ih,hp.not_dvd_one,
        show Alive p 0 [] 0 by simp [Alive,gain,hp.not_dvd_one]]
      omega
    have hne : i ≠ 0 := h.ne'
    have ha : Alive p 0 [D,U] i := by
      simp [Alive,gain,weight,next,Nat.not_dvd_of_pos_of_lt h hi]
    rw [ite_eq_right hne,show target [D,U] i = i by simp [target,next,Nat.sub_add_cancel h]]
    simp [ha,ih,net,delta]
    omega

theorem pattern_falls (hp : p.Prime) (he : E ⊆ range p) (hs : p-1 ≤ s) :
    falls (pattern E p s) = E.card := by
  obtain ⟨h₁,_,h₂⟩ := pattern_data hp he hs
  have := length_net (pattern E p s)
  omega

theorem build (hp : p.Prime) (hi : i < p) (he : E ⊆ range p) (hs : p-1 ≤ s)
    (hk : E.card ≤ k) :
    ∃ w, net w = s ∧ falls w = k ∧
      (∀ j ∈ E, ¬Alive p 0 w j) ∧ (i ∉ E → Alive p 0 w i) := by
  let a := hold i (k-E.card)
  let b := pattern E p s
  obtain ⟨ha,hn,hl⟩ := hold_data hp hi (k-E.card)
  obtain ⟨hb,hb',hl'⟩ := pattern_data hp he hs
  have hnet : net (a ++ b) = s := by rw [net_append,hn,hb,zero_add]
  refine ⟨a ++ b,hnet,?_,?_,?_⟩
  · have e := length_net (a ++ b)
    rw [List.length_append,hl,hl',hnet] at e
    omega
  · intro j hj h
    obtain ⟨hc,hd⟩ := (alive_append hp).mp h
    have he' := live_target hp hc
    rw [hn] at he'
    rw [show target a j = j by omega] at hd
    exact (excluded_iff.mp (show j ∈ excluded p b by rw [hb'];exact hj)).2 hd
  intro hi'
  apply (alive_append hp).mpr
  refine ⟨ha,?_⟩
  have h₁ := live_target hp ha
  rw [hn] at h₁
  rw [show target a i = i by unfold a;omega]
  by_contra he'
  exact hi' (hb' ▸ (excluded_iff.mpr ⟨hi,he'⟩))

variable (K : Type) [Field K] [CharP K p]

def Separates (p N s k : ℕ) (T : Finset ℕ) : Prop :=
  ∀ w v, net w = s → net v = s → falls w = k → falls v = k →
    (∀ i ∈ T, Agree p N w v i) → image K N p w = image K N p v

theorem enough (hp : p.Prime) (h : p ∣ N) (ht : T ⊆ window p N s)
    (hc : k ≤ T.card ∨ T = window p N s) : Separates K p N s k T := by
  intro w v hw hv a b he
  rw [window_test K hp h hw hv]
  have e (i) (hi : i ∈ T) : Nat.ModEq p (gain 0 w i) (gain 0 v i) :=
    ((trim_gain hp h (ht hi) hw).symm.trans (he i hi).1).trans (trim_gain hp h (ht hi) hv)
  rcases hc with hc|rfl
  · have eq := interpolate K (ht.trans (filter_subset _ _)) (a.trans b.symm) (a.trans_le hc) e
    exact fun i _ => equal_gain K eq i
  exact e

/-- For displacement at least p-1 the sufficient query budget is exact.
Any smaller subset misses a pair even when the total lengths are fixed. -/
theorem sample_iff (hp : p.Prime) (h : p ∣ N) (hs : p-1 ≤ s)
    (ht : T ⊆ window p N s) :
    Separates K p N s k T ↔ min k (window p N s).card ≤ T.card := by
  constructor
  · intro sep
    by_contra! hc
    obtain ⟨hk,hc'⟩ := lt_min_iff.mp hc
    obtain ⟨i,hi,hi'⟩ := exists_of_ssubset (show T ⊂ window p N s from ⟨ht,fun hx => hc'.not_ge (card_le_card hx)⟩)
    have hi0 := (window_iff.mp hi).1
    have sub := ht.trans (show window p N s ⊆ range p from filter_subset _ _)
    obtain ⟨w,hw,fw,ew,aw⟩ := build hp hi0 sub hs hk.le
    have hk' : (insert i T).card ≤ k := by rw [card_insert_of_notMem hi'];exact hk
    obtain ⟨v,hv,fv,ev,_⟩ := build hp hi0 (insert_subset (mem_range.mpr hi0) sub) hs hk'
    have eq : image K N p w = image K N p v := by
      apply sep w v hw hv fw fv
      intro j hj
      have hjp := mem_range.mp (sub hj)
      exact agree_dead (fun c => ew j hj ((trim hp h hjp hw).mp c).1)
        (fun c => ev j (mem_insert_of_mem hj) ((trim hp h hjp hv).mp c).1)
    have hj := agree_live (((word_tests K p N hp.pos h w v).mp eq) i hi0)
    have b := hj.mp ((trim hp h hi0 hw).mpr ⟨aw hi',hi⟩)
    exact ev i (mem_insert_self _ _) ((trim hp h hi0 hv).mp b).1
  intro e
  apply enough K hp h ht
  rcases min_le_iff.mp e with a|b
  · exact Or.inl a
  exact Or.inr (eq_of_subset_of_card_le ht b)

/-- The minimum number of downward letters for a prescribed set E of
silent columns within the observable window. -/
theorem least_falls (hp : p.Prime) (hs : p-1 ≤ s) (he : E ⊆ window p N s) :
    IsLeast {k : ℕ | ∃ w, net w = s ∧ falls w = k ∧
      ∀ j ∈ window p N s, (¬Alive p 0 w j ↔ j ∈ E)} E.card := by
  have he' : E ⊆ range p := he.trans (filter_subset _ _)
  obtain ⟨a,b,_⟩ := pattern_data hp he' hs
  refine ⟨⟨_,a,pattern_falls hp he' hs,fun j hj => ?_⟩,?_⟩
  · have hi := (window_iff.mp hj).1
    exact (and_iff_right hi).symm.trans (excluded_iff.symm.trans (by rw [b]))
  rintro k ⟨w,_,rfl,ea⟩
  apply le_trans _ (excluded_card hp w)
  apply card_le_card
  intro i hi
  exact excluded_iff.mpr ⟨mem_range.mp (he' hi),(ea _ (he hi)).mpr hi⟩

/-- All shortest words with the same prescribed mask represent the same element. -/
theorem shortest_unique (hp : p.Prime) (h : p ∣ N)
    (he : E ⊆ window p N s) (hw : net w = s) (hv : net v = s)
    (fw : falls w = E.card) (fv : falls v = E.card)
    (ew : ∀ i ∈ E, ¬Alive p N w i) (ev : ∀ i ∈ E, ¬Alive p N v i) :
    image K N p w = image K N p v :=
  enough K hp h he (Or.inl le_rfl) w v hw hv fw fv (fun i hi =>
    agree_dead (ew i hi) (ev i hi))

end WeylWalk
