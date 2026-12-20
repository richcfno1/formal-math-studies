import Five.Result

/-! A second interface matching the pair convention on page 420.
The period word p itself and its excess e are lists of letters. -/
namespace Five.Paper
open LimitWords

abbrev Pair := Word 5 × Word 5
def Repetition (u : Stream 5) (p e : Word 5) : Prop :=
  0 < p.length ∧ List.IsPrefix e (p ++ e) ∧ ∃ i, seg u i (p ++ e).length = p ++ e

def Free (u : Stream 5) : Prop :=
  ∀ p e, Repetition u p e → 4*(p ++ e).length ≤ 5*p.length

def AtLimit (u : Stream 5) (z : Pair) : Prop :=
  Repetition u z.1 z.2 ∧ 4*(z.1 ++ z.2).length = 5*z.1.length

def Exact (u : Stream 5) (n : Nat) : Prop :=
  ∃ xs : List Pair, xs.Nodup ∧ xs.length = n ∧ ∀ z, z ∈ xs ↔ AtLimit u z

def Conjecture : Prop :=
  (∃ u : Nat → Fin 5, Free u ∧ Exact u 45) ∧
  (∃ u : Nat → Fin 5, Free u ∧ Exact u 46 ∧ ∀ z, AtLimit u z → z.1.length = 4)

def cut (w : Word 5) : Pair := (w.take (4*w.length/5), w.drop (4*w.length/5))

theorem concat (w : Word 5) : (cut w).1 ++ (cut w).2 = w :=
  List.take_append_drop _ _

theorem cut_inj {x y : Word 5} (e : cut x = cut y) : x = y := by
  calc
    x = (cut x).1 ++ (cut x).2 := (concat x).symm
    _ = (cut y).1 ++ (cut y).2 := by rw [e]
    _ = y := concat y

theorem no_duplicates {ws : List (Word 5)} (ok : ws.Nodup) : (ws.map cut).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.nodup_cons] at ok
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ok.2⟩
    intro h
    obtain ⟨x,m,e⟩ := List.mem_map.mp h
    exact ok.1 (cut_inj e ▸ m)

variable {u : Stream 5}

theorem as_period (p e : Word 5) :
    Period (p ++ e) p.length ↔ 0 < p.length ∧ List.IsPrefix e (p ++ e) := by
  rw [Period, List.length_append, Nat.add_sub_cancel_left, List.drop_left,
    List.prefix_iff_eq_take, eq_comm (a := List.take _ _)]

theorem free (h : Dejean u) : Free u := by
  rintro p e ⟨hp,pref,i,occ⟩
  have per := (as_period p e).mpr ⟨hp,pref⟩
  have pos : 0 < (p++e).length := by simp; omega
  obtain ⟨d,least⟩ := least_exists _ pos
  have hd := least.2 _ per
  have b := h i (p++e).length d pos (by rwa [occ])
  change 4*(p++e).length ≤ 5*d at b
  omega

theorem atLimit_iff (h : Dejean u) (p e : Word 5) :
    AtLimit u (p,e) ↔ Critical u (p ++ e) ∧ cut (p ++ e) = (p,e) := by
  constructor
  · rintro ⟨⟨hp,pref,i,occ⟩,eq⟩
    change 0 < p.length at hp
    change 4*(p++e).length = 5*p.length at eq
    have per := (as_period p e).mpr ⟨hp,pref⟩
    have pos : 0 < (p++e).length := by simp; omega
    obtain ⟨d,least⟩ := least_exists _ pos
    have hd := least.2 _ per
    have b := h i (p++e).length d pos (by rwa [occ])
    change 4*(p++e).length ≤ 5*d at b
    refine ⟨⟨⟨i,occ⟩,p.length,by rwa [show p.length = d by omega],eq⟩,?_⟩
    rw [cut, show 4*(p++e).length/5 = p.length by omega, List.take_left, List.drop_left]
  · rintro ⟨⟨occ,d,least,eq⟩,back⟩
    have len := congrArg (fun z : Pair => z.1.length) back
    simp only [cut,List.length_take] at len
    have same : p.length = d := by omega
    have per : Period (p++e) p.length := by rw [same]; exact least.1
    have a := (as_period ..).mp per
    exact ⟨⟨a.1,a.2,occ⟩,by change 4*(p++e).length = 5*p.length; omega⟩

theorem literal {n : Nat} (h : Dejean u) (count : Counts u n) : Exact u n := by
  obtain ⟨ws,distinct,len,all⟩ := count
  refine ⟨ws.map cut,no_duplicates distinct,by simp [len],?_⟩
  rintro ⟨p,e⟩
  rw [List.mem_map, atLimit_iff h p e]
  constructor
  · rintro ⟨w,hw,he⟩
    have eq : p ++ e = w := by
      have hc := concat w
      rwa [he] at hc
    rw [eq]
    exact ⟨(all w).mp hw,he⟩
  · rintro ⟨crit,back⟩
    exact ⟨_,(all _).mpr crit,back⟩

theorem translate (result : Conjecture47) : Conjecture := by
  obtain ⟨⟨x,hx,cx⟩,⟨y,hy,cy,sh⟩⟩ := result
  refine ⟨⟨x,free hx,literal hx cx⟩,y,free hy,literal hy cy,?_⟩
  rintro ⟨p,e⟩ h
  obtain ⟨⟨⟨i,occ⟩,d,least,eq⟩,_⟩ := (atLimit_iff hy p e).mp h
  have pos : 0 < (p++e).length := by have := least.1.1; omega
  have d4 : d = 4 := sh i (p++e).length d pos (by rwa [occ]) eq
  change p.length = 4
  have b : 4*(p++e).length = 5*p.length := h.2
  omega

end Five.Paper
