import Std
namespace Nonchalant
open List
variable {α β γ : Type}

/-- No adjacent pair of equal nonempty factors. -/
def SF (w : List α) : Prop := ∀ z : List α, z≠[] → ¬(z++z <:+: w)

theorem SF.part {v w : List α} (h : SF w) (g : v <:+: w) : SF v :=
  fun z ne f => h z ne (f.trans g)

theorem SF.rev {w : List α} (h : SF w) : SF w.reverse := by
  intro z nz f
  have u := f.reverse
  rw [reverse_append,reverse_reverse] at u
  exact h z.reverse (by simpa) u

def flipCode (c : α → List β) : α → List β := fun x => (c x).reverse

theorem reverse_exp (c : α → List β) (w : List α) :
    (w.flatMap c).reverse=w.reverse.flatMap (flipCode c) := by
  rw [reverse_flatMap];rfl

theorem revCode (c : α → List β) : flipCode (flipCode c) = c := by
  funext i
  simp [flipCode]

/-- A marker recognizes the beginning of a tile and its label.
The marker length is allowed to depend on the tile. -/
structure Markers (c : α → List β) (f : α → γ) (T : α → Nat) : Prop where
  pos : ∀ i, 0<T i
  fit : ∀ i j, T i ≤ (c j).length
  starts : ∀ i j k d, d<(c j).length →
    ((c j).drop d ++ c k).take (T i)=(c i).take (T i) → d=0 ∧ f j=f i

theorem short_prefix {u v w : List α} (p : u <+: w) (q : v <+: w)
    (h : u.length≤v.length) : u <+: v := by
  rcases prefix_or_prefix_of_prefix p q with g|g
  · exact g
  · rw [g.eq_of_length_le h]
    simp

theorem short_suffix {u v w : List α} (p : u <:+ w) (q : v <:+ w)
    (h : u.length≤v.length) : u <:+ v := by
  have f := short_prefix p.reverse q.reverse (by simpa)
  simpa using f.reverse

theorem Markers.parse {c : α → List β} {f : α → γ} {T : α → Nat}
    (h : Markers c f T) {i : α} {u : List β} (pr : u <+: c i) (enough : T i≤u.length)
    {w : List α} {x y : List β} (e : w.flatMap c = x ++ u ++ y) :
    ∃ a j b, w=a++j::b ∧ a.flatMap c=x ∧ f j=f i := by
  have ep := h.pos i
  induction w generalizing x with
  | nil =>
    have := congrArg length e
    simp only [flatMap_nil,length_nil,length_append] at this
    omega
  | cons j w ih =>
    rw [flatMap_cons,append_assoc] at e
    by_cases lt : x.length<(c j).length
    · have t : ((c j).drop x.length ++ w.flatMap c).take (T i)=(c i).take (T i) := by
        obtain ⟨z,eq⟩ := pr
        rw [←drop_append_of_le_length (Nat.le_of_lt lt),e,drop_left,←eq,
          take_append_of_le_length enough,take_append_of_le_length enough]
      have aux : ∃ k, ((c j).drop x.length ++ c k).take (T i)=(c i).take (T i) := by
        cases w with
        | nil =>
          simp only [flatMap_nil,append_nil] at e t
          have a := congrArg length e
          simp only [length_append] at a
          exact ⟨j,by rw [take_append_of_le_length (by rw [length_drop];omega),t]⟩
        | cons k w =>
          rw [flatMap_cons,←append_assoc,take_append_of_le_length (by
            rw [length_append]; have := h.fit i k; omega)] at t
          exact ⟨k,t⟩
      obtain ⟨k,g⟩ := aux
      obtain ⟨l,z⟩ := h.starts i j k _ lt g
      exact ⟨[],j,w,rfl,by simp [show x=[] by simpa using l],z⟩
    have p : c j <+: x := short_prefix
      (w:=x++(u++y)) (e ▸ prefix_append _ _) (prefix_append _ _) (by omega)
    obtain ⟨v,ev⟩ := p
    rw [←ev,append_assoc] at e
    obtain ⟨a,k,b,rfl,el,ek⟩ := ih (x:=v) (by rw [append_assoc];exact append_cancel_left e)
    exact ⟨j::a,k,b,rfl,by rw [flatMap_cons,el,ev],ek⟩

def PrefixCode (c : α → List β) := ∀ a b, c a <+: c b → a=b

theorem PrefixCode.decode {c : α → List β} (h : PrefixCode c)
    (pos : ∀ i, 0<(c i).length) {a b : List α} (p : a.flatMap c <+: b.flatMap c) :
    a <+: b := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    cases b with
    | nil =>
      have t := p.length_le
      simp only [flatMap_cons,flatMap_nil,length_append,length_nil] at t
      have := pos i
      omega
    | cons j b =>
      rw [flatMap_cons,flatMap_cons] at p
      have eq : i=j := by
        rcases prefix_or_prefix_of_prefix ((prefix_append _ _).trans p)
            (prefix_append (c j) _) with g|g
        · exact h i j g
        · exact (h j i g).symm
      subst j
      obtain ⟨v,e⟩ := p
      rw [append_assoc] at e
      obtain ⟨t,u⟩ := ih (b:=b) ⟨v,append_cancel_left e⟩
      exact ⟨t,by simp [u]⟩
end Nonchalant
