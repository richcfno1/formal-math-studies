import Reduction

noncomputable section
namespace Campbell
open scoped Classical


variable {b d x y m n c i j r s : ℕ}

def low (hb : 2≤b) : Fin b := ⟨0,by omega⟩
def high (hb : 2≤b) : Fin b := ⟨1,hb⟩
def parity (hb : 2≤b) (i : ℕ) : Fin b := ⟨i%2,by omega⟩

theorem high_ne (hb : 2≤b) : high hb ≠ low hb :=
  fun h => (by decide : 1≠0) (congrArg Fin.val h)

def unary (hb : 2≤b) (k : ℕ) : List (Fin b) := List.replicate k (high hb) ++ [low hb]

def offset (hb : 2≤b) (k : ℕ) : List (Fin b) := unary hb (k/2) ++ [parity hb k]

theorem unary_prefix (hb : 2≤b) {u v : List (Fin b)}
    (h : unary hb i ++ u = unary hb j ++ v) : i=j ∧ u=v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      simp [unary,List.replicate_succ,(high_ne hb).symm] at h
  | succ i ih =>
    cases j with
    | zero => simp [unary,List.replicate_succ,high_ne hb] at h
    | succ j =>
      have hu : unary hb i ++ u = unary hb j ++ v := by
        simpa [unary,List.replicate_succ] using h
      obtain ⟨rfl,rfl⟩ := ih hu
      exact ⟨rfl,rfl⟩

theorem offset_prefix (hb : 2≤b) {u v : List (Fin b)}
    (h : offset hb i ++ u = offset hb j ++ v) : i=j ∧ u=v := by
  simp only [offset,List.append_assoc,List.singleton_append] at h
  obtain ⟨he,hr⟩ := unary_prefix hb h
  obtain ⟨hp,ht⟩ := List.cons.inj hr
  have hx : i%2=j%2 := congrArg Fin.val hp
  exact ⟨by omega,ht⟩

def flag (hb : 2≤b) (p : Bool) : Fin b := if p then high hb else low hb

theorem flag_inj (hb : 2≤b) {p q : Bool} (he : flag hb p=flag hb q) : p=q := by
  cases p <;> cases q <;> simp_all [flag,high_ne,(high_ne hb).symm]

def code (hb : 2≤b) : Trace b → List (Fin b)
  | .atom k u => offset hb k ++ [low hb,u]
  | .op k p l r => offset hb k ++ (high hb::flag hb p::(code hb l ++ code hb r))

theorem code_prefix (hb : 2≤b) {t w : Trace b} {u v : List (Fin b)}
    (h : code hb t ++ u = code hb w ++ v) : t=w ∧ u=v := by
  induction t generalizing w u v with
  | atom k a =>
    cases w with
    | atom j b =>
      simp only [code,List.append_assoc,List.cons_append,List.nil_append] at h
      obtain ⟨rfl,he⟩ := offset_prefix hb h
      simp only [List.cons.injEq,true_and] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨rfl,rfl⟩
    | op j p l r =>
      simp only [code,List.append_assoc,List.cons_append,List.nil_append] at h
      exact ((high_ne hb).symm (List.cons.inj (offset_prefix hb h).2).1).elim
  | op k p l r hl hr =>
    cases w with
    | atom j a =>
      simp only [code,List.append_assoc,List.cons_append,List.nil_append] at h
      exact (high_ne hb (List.cons.inj (offset_prefix hb h).2).1).elim
    | op j q x y =>
      simp only [code,List.append_assoc,List.cons_append] at h
      obtain ⟨rfl,he⟩ := offset_prefix hb h
      simp only [List.cons.injEq,true_and] at he
      obtain rfl := flag_inj hb he.1
      obtain ⟨rfl,hx⟩ := hl he.2
      obtain ⟨rfl,rfl⟩ := hr hx
      exact ⟨rfl,rfl⟩

theorem code_length (hb : 2≤b) (t : Trace b) :
    2*(code hb t).length ≤ t.mass+8*t.nodes := by
  induction t with
  | atom k a => simp [code,offset,unary,Trace.nodes,Trace.mass];omega
  | op k p l r hl hr =>
    simp [code,offset,unary,Trace.nodes,Trace.mass]
    omega

end Campbell
