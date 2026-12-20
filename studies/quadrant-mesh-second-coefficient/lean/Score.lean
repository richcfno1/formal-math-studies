import Split

namespace Quadrant
noncomputable section
open Finset
variable {u v w : Word} {n i j : ℕ}

open scoped Classical

/-- Prefix is stored in reverse order. The first flag records whether
    a larger point on the right is still needed. -/
def Hit (r : Bool) (l : ℕ) (p : Word) (x : ℕ) (b : Word) : Prop :=
  (r = false ∨ ∃ y ∈ b, x < y) ∧
  l ≤ (p.filter (x < ·)).length ∧ (∃ y ∈ p, y < x)

def scan (r : Bool) (l : ℕ) (p : Word) : Word → ℕ
  | [] => 0
  | x::b => (if Hit r l p x b then 1 else 0) + scan r l (x::p) b

def score (r : Bool) (l : ℕ) (w : Word) := scan r l [] w

theorem scan_lift (j l : ℕ) (r : Bool) (u p : Word) :
    scan r l (lift j p) (lift j u) = scan r l p u := by
  induction u generalizing p with
  | nil => rfl
  | cons x b ih =>
    have h : Hit r l (lift j p) (x+j) (lift j b) ↔ Hit r l p x b := by
      simp [Hit,lift,List.filter_map,Function.comp_def]
    rw [show lift j (x::b) = (x+j)::lift j b from rfl,scan,scan,
      show (x+j)::lift j p = lift j (x::p) from rfl,ih,h]

theorem prefix_scan (r : Bool) (l : ℕ) (p : Word) (h : ∀ x ∈ u, x<n) :
    scan r l p (u ++ n::v) =
      scan false l p u + scan r l (u.reverse ++ p) (n::v) := by
  induction u generalizing p with
  | nil => rw [List.nil_append,scan,zero_add,List.reverse_nil,List.nil_append]
  | cons x a ih =>
    have e : Hit r l p x (a ++ n::v) ↔ Hit false l p x a := by
      have t : ∃ y ∈ a ++ n::v, x<y := ⟨n,by simp,h x (by simp)⟩
      simp only [Hit,t,or_true,true_or]
    rw [List.cons_append,scan,scan,ih _ (fun y hy => h y (by simp [hy])),e]
    simp [add_assoc]

theorem suffix_scan (r : Bool) (l : ℕ) (p : Word) (h : ∀ x ∈ v, ∀ y ∈ u, x<y) :
    scan r l (p ++ u) v = scan r (l-u.length) p v := by
  induction v generalizing p with
  | nil => rfl
  | cons x b ih =>
    have h' := h x (by simp)
    have t : u.filter (x < ·) = u :=
      List.filter_eq_self.mpr (fun y hy => decide_eq_true (h' y hy))
    have s : (∃ y ∈ p ++ u, y < x) ↔ (∃ y ∈ p, y < x) := by
      constructor
      · rintro ⟨y,hy,z⟩
        rcases List.mem_append.mp hy with k|k
        · exact ⟨y,k,z⟩
        have := h' y k
        omega
      rintro ⟨y,hy,z⟩
      exact ⟨y,by simp [hy],z⟩
    have e : Hit r l (p ++ u) x b ↔ Hit r (l-u.length) p x b := by
      rw [Hit,Hit,List.filter_append,t,List.length_append,s,Nat.sub_le_iff_le_add]
    rw [scan,scan,e,← List.cons_append,ih _ (fun y hy => h y (by simp [hy]))]


theorem split_score (r : Bool) (l : ℕ) (e : i+j=n) (hu : Valid i u) (hv : Valid j v) :
    score r l (join n j u v) =
    score false l u + ((if r=false ∧ l=0 ∧ 0<i then 1 else 0) +
      score r (l-(i+1)) v) := by
  obtain ⟨lu,_,bu,_⟩ := info.mp hu
  obtain ⟨_,_,bv,_⟩ := info.mp hv
  have h (x : ℕ) (hx : x ∈ lift j u) : j ≤ x ∧ x<n := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := bu _ hy
    omega
  let p := (lift j u).reverse
  have hp (x : ℕ) (hx : x ∈ p) := h x (List.mem_reverse.mp hx)
  have pl : p.length = i := by simp [p,lift,lu]
  have a : (∃ y ∈ p, y<n) ↔ 0<i := by
    rw [← pl,List.length_pos_iff_exists_mem]
    exact ⟨fun ⟨y,hy,_⟩ => ⟨y,hy⟩,fun ⟨y,hy⟩ => ⟨y,hy,(hp _ hy).2⟩⟩
  have g : ¬∃ y ∈ v, n<y := by
    rintro ⟨y,hy,lt⟩
    have := bv _ hy
    omega
  have t : p.filter (n < ·) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have := (hp x hx).2
    simp [show ¬ n<x by omega]
  have hit : Hit r l p n v ↔ r=false ∧ l=0 ∧ 0<i := by simp only
    [Hit,g,or_false,t,List.length_nil,Nat.le_zero,a]
  have b : ∀ x ∈ v, ∀ y ∈ n::p, x<y := by
    intro x hx y hy
    have := bv _ hx
    rcases List.mem_cons.mp hy with rfl|h'
    · omega
    have := hp _ h'
    omega
  have q := suffix_scan r l [] b
  rw [List.nil_append,List.length_cons,pl] at q
  rw [score,join,prefix_scan _ _ _ (fun x hx => (h x hx).2),List.append_nil,scan]
  change scan false l [] (lift j u) + ((if Hit r l p n v then 1 else 0) +
    scan r l (n::p) v) = _
  rw [hit,q,show scan false l [] (lift j u) = score false l u from scan_lift j l false u []]
  split <;> simp_all only [score]

theorem small_scan (r : Bool) {l : ℕ} (p : Word) (h : p.length+w.length ≤ l) :
    scan r l p w = 0 := by
  induction w generalizing p with
  | nil => rfl
  | cons x t ih =>
    simp only [List.length_cons] at h
    have g : ¬Hit r l p x t := fun e => by
      have := e.2.1.trans (List.length_filter_le _ _)
      omega
    rw [scan,ite_eq_right g,ih _ (by simp; omega)]

end
end Quadrant
