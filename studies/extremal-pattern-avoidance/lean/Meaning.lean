import Std
namespace Patterns
open List
variable {α β : Type}

/-- Patterns are finite strings of variable names. -/
abbrev Pattern := List Nat

/-- Strict is the "if and only if" convention in the journal.
For strict=false equal images of different variables are allowed. -/
def Admits (strict : Bool) (p : Pattern) (f : Nat → List α) :=
  (∀ i∈p, f i≠[]) ∧
  (strict=true → ∀ i∈p, ∀ j∈p, f i=f j → i=j)

def Contains (strict : Bool) (p : Pattern) (w : List α) :=
  ∃ f : Nat → List α, Admits strict p f ∧ p.flatMap f <:+: w

def Avoid (strict : Bool) (p : Pattern) (w : List α) := ¬Contains strict p w

def Arbitrary (strict : Bool) (p : Pattern) (n : Nat) :=
  ∀ m, ∃ w : List (Fin n), m≤w.length ∧ Avoid strict p w

def Index (strict : Bool) (p : Pattern) (k : Nat) :=
  Arbitrary strict p k ∧ ∀ n, Arbitrary strict p n → k≤n

def Extremal (strict : Bool) (p : Pattern) (w : List α) :=
  Avoid strict p w ∧ ∀ u v, w=u++v → ∀ a, Contains strict p (u++a::v)

def Conjecture15 (s : Bool) := ∀ p : Pattern, p≠[] →
  ∀ k, Index s p k → ∀ w : List (Fin (k+1)), ¬Extremal s p w

theorem Contains.part {s : Bool} {p : Pattern} {u v : List α}
    (h : Contains s p u) (g : u <:+: v) : Contains s p v := by
  obtain ⟨f,a,t⟩ := h
  exact ⟨f,a,t.trans g⟩

theorem Contains.around {s : Bool} {p : Pattern} {u : List α} (h : Contains s p u)
    (x y : List α) : Contains s p (x++u++y) := h.part ⟨x,y,rfl⟩

theorem unique_image {l : List α} (n : l.Nodup) (f : α → β) :
    (l.map f).Nodup ↔ ∀ i∈l, ∀ j∈l, f i=f j → i=j := by
  constructor
  · intro t i hi j hj h
    obtain ⟨a,ia,rfl⟩ := getElem_of_mem hi
    obtain ⟨b,ib,rfl⟩ := getElem_of_mem hj
    have g : (l.map f)[a]'(by simpa)=(l.map f)[b]'(by simpa) := by
      simpa using h
    have e := t.getElem_inj.mp g
    subst b
    rfl
  · intro t
    rw [nodup_iff_pairwise_ne,pairwise_map,pairwise_iff_getElem]
    intro i j hi hj l e
    have u := n.getElem_inj.mp (t _ (getElem_mem hi) _ (getElem_mem hj) e)
    omega

theorem images_from_list [Inhabited β] (ws : List β) :
    ∃ f : Nat → β, (range ws.length).map f=ws := by
  cases ws with
  | nil =>
    -- The empty-list case needs a default value of the codomain.
    exact ⟨fun _ => default,rfl⟩
  | cons x w =>
    let ws := x::w
    refine ⟨fun i => ws[i]?.getD x,?_⟩
    change (range ws.length).map _=ws
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [getElem?_eq_getElem hi]

def pat (q : Nat) : Pattern := 0 :: 1 :: 1 :: ((range q).map (·+2) ++ [0])

theorem support (q : Nat) : range (q+2)=0 :: 1 :: (range q).map (·+2) := by
  rw [range_succ_eq_map,range_succ_eq_map,map_cons,map_map]
  rfl

theorem tokens (q i : Nat) : i ∈ pat q ↔ i ∈ range (q+2) := by
  rw [support,pat]
  simp only [mem_cons,mem_append,not_mem_nil,or_false]
  grind only

def Legal (s : Bool) (ws : List (List α)) :=
  (∀ z∈ws, z≠[]) ∧ (s=true → ws.Nodup)

theorem admits_pat (q : Nat) (s : Bool) (f : Nat → List α) :
    Admits s (pat q) f ↔ Legal s ((range (q+2)).map f) := by
  simp only [Admits,tokens,Legal,unique_image nodup_range,mem_map]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨?_,g⟩
    rintro _ ⟨i,a,rfl⟩
    exact h i a
  · rintro ⟨h,g⟩
    exact ⟨fun i a => h _ ⟨i,a,rfl⟩,g⟩

theorem contains_pat {q : Nat} {s : Bool} {w : List α} :
    Contains s (pat q) w ↔ ∃ (x y : List α) (zs : List (List α)),
      zs.length=q ∧ Legal s (x::y::zs) ∧ x++y++y++zs.flatten++x <:+: w := by
  constructor
  · rintro ⟨f,a,t⟩
    rw [admits_pat,support,map_cons,map_cons] at a
    refine ⟨_,_,_,by simp,a,?_⟩
    simpa only [pat,flatMap_cons,flatMap_append,flatMap_nil,append_nil,append_assoc,
      ←flatMap_def] using t
  · rintro ⟨x,y,zs,l,a,t⟩
    obtain ⟨f,h⟩ := images_from_list (x::y::zs)
    rw [length_cons,length_cons,l] at h
    refine ⟨f,(admits_pat _ _ _).mpr (by rw [h];exact a),?_⟩
    rw [support,map_cons,map_cons,cons.injEq,cons.injEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    rw [←h] at t
    simpa only [pat,flatMap_cons,flatMap_append,flatMap_nil,append_nil,append_assoc,
      ←flatMap_def] using t
end Patterns
