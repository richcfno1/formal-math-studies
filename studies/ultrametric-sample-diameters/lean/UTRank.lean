import UTUpper

/-! # Canonical child records -/

namespace TreeD
open Finset
variable {P : Pool} {p q : Merge} {t n : ℕ} {D : Choice} {T U : Schedule} {L : History}

/-- A live rank has a unique size and was produced before the current step. -/
def Typed (P : Pool) (t : ℕ) :=
  (∀ a b i, i ∈ P a → i ∈ P b → a=b) ∧ (∀ a i, i ∈ P a → i < t)

theorem old_or_new {a i : ℕ} (h : i ∈ advance P t p D a) :
    (a = p.1+p.2 ∧ i = t) ∨ i ∈ P a := by
  unfold advance at h
  split at h
  · rcases mem_insert.mp h with e|h
    · exact Or.inl ⟨by assumption,e⟩
    exact Or.inr h
  right
  split at h
  · exact (mem_sdiff.mp h).1
  split at h
  · exact (mem_sdiff.mp h).1
  exact h

theorem typed_step (h : Typed P t) (p : Merge) (D : Choice) :
    Typed (advance P t p D) (t+1) := by
  constructor
  · intro a b i ha hb
    rcases old_or_new ha with ⟨rfl,rfl⟩|ha'
    · rcases old_or_new hb with ⟨rfl,_⟩|hb'
      · rfl
      exact (h.2 _ _ hb').false.elim
    rcases old_or_new hb with ⟨rfl,rfl⟩|hb'
    · exact (h.2 _ _ ha').false.elim
    exact h.1 a b i ha' hb'
  · intro a i ha
    rcases old_or_new ha with ⟨_,rfl⟩|ha'
    · omega
    exact Nat.lt_succ_of_lt (h.2 _ _ ha')

theorem read_choice (h : Typed P t) (hp : Ordered p) (hq : Ordered q)
    (h1 : D ∈ options P p) (h2 : D ∈ options P q) : p=q := by
  obtain ⟨ha,hb⟩ := mem_product.mp h1
  obtain ⟨hc,hd⟩ := mem_product.mp h2
  obtain ⟨pa,ea⟩ := mem_powersetCard.mp ha
  obtain ⟨pb,eb⟩ := mem_powersetCard.mp hb
  obtain ⟨qa,ec⟩ := mem_powersetCard.mp hc
  obtain ⟨qb,ed⟩ := mem_powersetCard.mp hd
  have hl : p.1=q.1 := by
    by_cases hl : 0 < D.1.card
    · obtain ⟨i,hi⟩ := card_pos.mp hl
      exact h.1 _ _ i (pa hi) (qa hi)
    unfold takeA at ea ec
    split_ifs at * <;> omega
  refine Prod.ext hl ?_
  by_cases hr : 0 < D.2.card
  · obtain ⟨i,hi⟩ := card_pos.mp hr
    exact h.1 _ _ i (pb hi) (qb hi)
  obtain ⟨hlp,hrp⟩ := hp
  obtain ⟨hlq,hrq⟩ := hq
  unfold takeB at eb ed
  split_ifs at * <;> omega

theorem read_history (h : Typed P t) (ho : ∀ p ∈ T, Ordered p) (hu : ∀ p ∈ U, Ordered p)
    (h1 : L ∈ histories P t T) (h2 : L ∈ histories P t U) : T = U := by
  induction T generalizing P t L U with
  | nil =>
    cases U with
    | nil => rfl
    | cons q U =>
      rw [histories,mem_singleton] at h1
      subst L
      simp [histories] at h2
  | cons p T ih =>
    obtain ⟨D,hD,hL⟩ := mem_biUnion.mp h1
    obtain ⟨L,hL',rfl⟩ := mem_image.mp hL
    cases U with
    | nil => simp [histories] at h2
    | cons q U =>
      obtain ⟨E,hE,hM⟩ := mem_biUnion.mp h2
      obtain ⟨M,hM',he⟩ := mem_image.mp hM
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp ho
      obtain ⟨hq,hv⟩ := List.forall_mem_cons.mp hu
      obtain rfl := read_choice h hp hq hD hE
      exact congrArg (List.cons p) (ih (typed_step h _ _) ht hv hL' hM')

theorem record_injective : Function.Injective (@Ranked.record n) := by
  rintro ⟨T,L,ht,hL⟩ ⟨U,M,hu,hM⟩ he
  change L=M at he
  subst M
  have h := read_history (P := start) (t := 1) (by simp [Typed,start])
    (ordered_all ht.2.1) (ordered_all hu.2.1) hL hM
  subst U
  rfl

def live (P : Pool) (i : ℕ) := ∃ a, i ∈ P a
def chosen (D : Choice) (i : ℕ) := i ∈ D.1 ∨ i ∈ D.2
def uses (L : History) (i : ℕ) := (L.filter fun D => decide (i ∈ D.1 ∨ i ∈ D.2)).length

theorem used_live (hD : D ∈ options P p) (i : ℕ) : chosen D i → live P i := by
  obtain ⟨hl,hr⟩ := mem_product.mp hD
  exact fun h => h.elim (fun h1 => ⟨_,(mem_powersetCard.mp hl).1 h1⟩)
    (fun h2 => ⟨_,(mem_powersetCard.mp hr).1 h2⟩)

theorem next_live (ht : Typed P t) (hp : Ordered p) (hD : D ∈ options P p) (i : ℕ) :
    live (advance P t p D) i ↔ (live P i ∧ ¬chosen D i) ∨ i=t := by
  constructor
  · rintro ⟨a,hi⟩
    rcases old_or_new hi with ⟨_,e⟩|h
    · exact Or.inr e
    refine Or.inl ⟨⟨a,h⟩,?_⟩
    obtain ⟨hl,hr⟩ := mem_product.mp hD
    obtain ⟨ha,hb⟩ := hp
    rintro (hd|hd)
    · obtain rfl := ht.1 _ _ _ h ((mem_powersetCard.mp hl).1 hd)
      rw [advance,ite_eq_right (show p.1 ≠ p.1+p.2 by omega),ite_eq_left rfl] at hi
      exact (mem_sdiff.mp hi).2 hd
    have hne : p.2 ≠ p.1 := by
      intro he
      have hc := (mem_powersetCard.mp hr).2
      have hv := card_pos.mpr (show D.2.Nonempty from ⟨i,hd⟩)
      rw [show takeB p = 0 by simp [takeB,he]] at hc
      omega
    obtain rfl := ht.1 _ _ _ h ((mem_powersetCard.mp hr).1 hd)
    rw [advance,ite_eq_right (show p.2 ≠ p.1+p.2 by omega),ite_eq_right hne,ite_eq_left rfl] at hi
    exact (mem_sdiff.mp hi).2 hd
  · rintro (⟨⟨z,hz⟩,hn⟩|rfl)
    · refine ⟨z,?_⟩
      unfold advance
      rw [chosen,not_or] at hn
      split_ifs <;> simp [hz,hn]
    exact ⟨p.1+p.2,by simp [advance]⟩

theorem final_live {s : Stock} (ht : Typed P t) (hs : Tracks P s t)
    (hp : Ordered p) (hD : D ∈ options P p) (he : step s p = stack n 1) (i : ℕ) :
    live P i → chosen D i := by
  intro hi
  by_contra hn
  let Q := advance P t p D
  have hh := tracking hs hD
  rw [he] at hh
  obtain ⟨a,ha⟩ := (next_live ht hp hD i).mpr (Or.inl ⟨hi,hn⟩)
  obtain ⟨b,hb⟩ := (next_live ht hp hD t).mpr (Or.inr rfl)
  have h1 := (hh a).1
  have h2 := (hh b).1
  have hl := card_pos.mpr (show (Q a).Nonempty from ⟨_,ha⟩)
  have hr := card_pos.mpr (show (Q b).Nonempty from ⟨_,hb⟩)
  change (Q a).card = _ at h1
  change (Q b).card = _ at h2
  unfold stack at h1 h2
  split_ifs at h1 h2 <;> try omega
  have heq : b=a := by omega
  subst b
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h1
  change i ∈ Q a at ha
  change t ∈ Q a at hb
  rw [hz,mem_singleton] at ha hb
  obtain ⟨u,hu⟩ := hi
  have := ht.2 _ _ hu
  omega

open scoped Classical

theorem live_formula {s : Stock} (ht : Typed P t) (hs : Tracks P s t)
    (hg : legal s (p::T)) (he : endStock s (p::T) = stack n 1)
    (hL : L ∈ histories P t (p::T)) (i : ℕ) :
    uses L i = if live P i ∨ (t ≤ i ∧ i < t+T.length) then 1 else 0 := by
  induction T generalizing p P t s L with
  | nil =>
    obtain ⟨D,hd,hM⟩ := mem_biUnion.mp hL
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hM
    rw [histories,mem_singleton] at hm
    subst M
    rw [legal] at hg
    have hx : chosen D i ↔ live P i :=
      ⟨used_live hd i,final_live ht hs hg.1.1 hd he i⟩
    by_cases h : chosen D i
    · have hu := hx.mp h
      simp [uses,show i ∈ D.1 ∨ i ∈ D.2 from h,hu]
    have hu := mt hx.mpr h
    simp [uses, show ¬(i ∈ D.1 ∨ i ∈ D.2) from h,hu]
  | cons q T ih =>
    obtain ⟨D,hd,hM⟩ := mem_biUnion.mp hL
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hM
    rw [legal] at hg
    have hv := ih (typed_step ht _ _) (tracking hs hd) hg.2 he hm
    simp only [List.length_cons,next_live ht hg.1.1 hd] at hv ⊢
    have hk : live P i → i < t := fun ⟨a,ha⟩ => ht.2 a i ha
    have hl := used_live hd i
    have hu : uses (D::M) i = uses M i + (if chosen D i then 1 else 0) := by
      unfold uses chosen
      by_cases h : i ∈ D.1 ∨ i ∈ D.2 <;> simp [h]
    rw [hu,hv]
    by_cases h : chosen D i
    · have h1 := hl h
      have h2 := hk h1
      simp [h,h1,show i ≠ t by omega,show ¬ t+1 ≤ i by omega]
    by_cases h1 : live P i
    · simp [h,h1]
    simp only [h,h1,not_false_eq_true,false_and,false_or,ite_false,add_zero]
    exact if_congr (by omega) rfl rfl

theorem child_once (x : Ranked n) (hn : 1 < n) (i : ℕ) :
    uses x.record i = if 0 < i ∧ i < n-1 then 1 else 0 := by
  rcases x with ⟨T,L,⟨hl,hg,he,_⟩,hL⟩
  cases T with
  | nil => simp at hl;omega
  | cons p T =>
    have hv := live_formula (P := start) (t := 1) (by simp [Typed,start])
      (by simp [Tracks,start,blank]) hg he hL i
    simp only [List.length_cons] at hl
    change uses L i = _
    rw [hv]
    have hn : ¬ live start i := by simp [live,start]
    simp only [hn,false_or,show 1+T.length=n-1 by omega]
    exact if_congr (by omega) rfl rfl

end TreeD
