import Syn
namespace Nonchalant
open List
variable {α β γ : Type}
variable {c : α → List β} {f : α → γ} {A B : α → Nat}

/-- The local checks needed for a particular tiling. -/
def Local (c : α → List β) (w : List α) : Prop :=
  ∀ z, z <:+: w → z.length≤3 → SF (z.flatMap c)

theorem Local.rev {w : List α} (h : Local c w) : Local (flipCode c) w.reverse := by
  intro z g l
  have t := g.reverse
  rw [reverse_reverse] at t
  have a := (h z.reverse t (by simpa)).rev
  rwa [reverse_exp,reverse_reverse] at a

def Comparable (c : α → List β) := ∀ i j k, (c i).length≤(c j).length+(c k).length

theorem near_end {left : List α} {i : α} {u v x z : List β}
    (cmp : Comparable c) (eq : c i=u++v) (e : left.flatMap c++u=x++z)
    (l : z.length<v.length) :
    ∃ b, b <:+ left ∧ b.length≤2 ∧ (z <:+ b.flatMap c++u) := by
  generalize hg : left.reverse = r
  have er := congrArg reverse hg
  rw [reverse_reverse] at er
  cases r with
  | nil => exact ⟨left,by simp,by rw [er];simp,⟨x,e.symm⟩⟩
  | cons j r =>
    cases r with
    | nil => exact ⟨left,by simp,by rw [er];simp,⟨x,e.symm⟩⟩
    | cons k r =>
      have el : left=r.reverse++[k,j] := by simp [er]
      refine ⟨[k,j],⟨_,el.symm⟩,by simp,?_⟩
      rw [el,flatMap_append,append_assoc] at e
      have g := cmp i k j
      rw [eq,length_append] at g
      apply short_suffix (w:=x++z) (suffix_append x z) (e ▸ suffix_append _ _)
      simp only [flatMap_cons,flatMap_nil,length_append,length_nil]
      omega

theorem end_marker (mk : Markers (flipCode c) f B) {i : α}
    {left : List α} {u v x y : List β} (eq : c i=u++v)
    (en : B i≤v.length) (e : left.flatMap c++u=x++(v++y)) :
    ∃ a j b, left=a++j::b ∧ a.flatMap c++c j=x++v ∧ f j=f i := by
  have h : (i :: left.reverse).flatMap (flipCode c) =
      (v.reverse ++ y.reverse) ++ v.reverse ++ x.reverse := by
    rw [flatMap_cons,←reverse_exp,show flipCode c i=v.reverse++u.reverse by
      simp [flipCode,eq]]
    rw [append_assoc,←reverse_append,e]
    simp [append_assoc]
  have p : v.reverse <+: flipCode c i := ⟨u.reverse,by simp [flipCode,eq]⟩
  obtain ⟨a,j,b,g,t,q⟩ := mk.parse p (by simpa) h
  cases a with
  | nil =>
    have f := congrArg length t
    simp only [flatMap_nil,length_nil,length_append,length_reverse] at f
    have := mk.pos i
    omega
  | cons k a =>
    simp only [cons_append,cons.injEq] at g
    obtain ⟨rfl,r⟩ := g
    have s := congrArg reverse r
    rw [reverse_reverse,reverse_append,reverse_cons,append_assoc, singleton_append] at s
    refine ⟨b.reverse,j,a.reverse,s,?_,q⟩
    have w := congrArg (fun v => v.flatMap (flipCode c)) (show i::left.reverse =
        (i::a)++j::b by simp [r])
    rw [h,flatMap_append,t,append_assoc] at w
    have z := append_cancel_left w
    have z' := congrArg reverse z
    simp [flatMap_cons,reverse_exp,revCode,flipCode] at z'
    exact z'.symm

theorem right_half (cmp : Comparable c) (pf : PrefixCode c)
    (mk : Markers (flipCode c) f B)
    {left right : List α} {i : α} {u v x z y : List β}
    (eq : c i=u++v) (en : B i≤v.length) (e : left.flatMap c++u=x++z)
    (r : v++right.flatMap c=z++y) (nz : z≠[])
    (inp : SF ((left++i::right).map f)) (loc : Local c (left++i::right)) : False := by
  by_cases lt : z.length<v.length
  · obtain ⟨b,s,n,g⟩ := near_end cmp eq e lt
    have p := short_prefix (w:=z++y) (prefix_append z y) (r ▸ prefix_append _ _)
      (Nat.le_of_lt lt)
    obtain ⟨a,e'⟩ := s
    have h := loc (b++[i]) ⟨a,right,by simp [←e',append_assoc]⟩ (by simp;omega)
    obtain ⟨m,t⟩ := g
    obtain ⟨k,j⟩ := p
    apply h z nz
    exact ⟨m,k,by simp only [flatMap_append,flatMap_cons,flatMap_nil,append_nil,eq,←j,
      ←append_assoc];rw [t]⟩
  have p := short_prefix (w:=z++y) (r ▸ prefix_append _ _) (prefix_append z y)
    (Nat.le_of_not_lt lt)
  obtain ⟨t,et⟩ := p
  rw [←et] at e r
  obtain ⟨a,j,b,l,g,q⟩ := end_marker mk eq en e
  rw [l,flatMap_append,flatMap_cons,←append_assoc,g,append_assoc,append_assoc] at e
  have t' := append_cancel_left (append_cancel_left e)
  rw [←t',append_assoc] at r
  have s := append_cancel_left r
  have pos (i : α) : 0<(c i).length := by
    have v := mk.fit i i
    rw [flipCode,length_reverse] at v
    exact Nat.lt_of_lt_of_le (mk.pos _) v
  obtain ⟨d,ed⟩ := pf.decode pos (show b.flatMap c <+: right.flatMap c from
    ⟨u++y,by rw [←append_assoc,s]⟩)
  rw [l,←ed] at inp
  apply inp (f i::b.map f) (by simp)
  exact ⟨a.map f,d.map f,by simp [q,append_assoc]⟩
end Nonchalant
