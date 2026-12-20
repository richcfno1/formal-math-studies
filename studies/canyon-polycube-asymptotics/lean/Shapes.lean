import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
namespace Canyon

abbrev Line := List ℕ
abbrev Pair := Line × Line
def pos (x : Line) : Prop := ∀ j ∈ x, 1 ≤ j

def box (v : ℕ) : ℕ → Finset Line
  | 0 => {[]}
  | m+1 => ((Icc 1 v) ×ˢ box v m).image fun p => p.1 :: p.2

theorem cons_inj : Function.Injective (fun p : ℕ × Line => p.1 :: p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem mem_box {x : Line} {v m : ℕ} :
    x ∈ box v m ↔ x.length = m ∧ pos x ∧ ∀ j ∈ x, j ≤ v := by
  induction m generalizing x with
  | zero => simp [box,pos]; aesop
  | succ m ih =>
    cases x with
    | nil => simp [box]
    | cons a x =>
      simp [box,pos,mem_product,ih]
      tauto

def peak : Line → ℕ
  | [] => 0
  | a::x => max a (peak x)

theorem mem_le {a : ℕ} {x : Line} (h : a ∈ x) : a ≤ peak x := by
  induction x with
  | nil => simp at h
  | cons b x ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl|g
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih g)

theorem peak_mem {x : Line} (h : x ≠ []) : peak x ∈ x := by
  induction x with
  | nil => contradiction
  | cons a x ih =>
    cases x with
    | nil => simp [peak]
    | cons b x =>
      rcases le_total a (peak (b::x)) with g|g
      · rw [peak,max_eq_right g]
        exact List.mem_cons_of_mem _ (ih (by simp))
      · rw [peak,max_eq_left g]
        exact List.mem_cons_self

theorem peak_le_sum (x : Line) : peak x ≤ x.sum := by
  induction x with
  | nil => simp [peak]
  | cons a x ih => simp [peak]; omega

theorem len_le {x : Line} (h : pos x) : x.length ≤ x.sum := by
  induction x with
  | nil => simp
  | cons a x ih =>
    obtain ⟨g,hx⟩ := List.forall_mem_cons.mp h
    have := ih hx
    simp only [List.length_cons,List.sum_cons]
    omega

def cost (l : ℕ) (x : Line) := (x.map fun j => j + min l j).sum
def cap (l : ℕ) (x : Line) := (x.map fun j => min l j).sum
def vol (x y : Line) := (x.map fun a => cap a y).sum

theorem vol_sym (x y : Line) : vol x y = vol y x := by
  have eq (a : ℕ) (r t : Line) : vol r (a::t) = cap a r + vol r t := by
    induction r with
    | nil => simp [vol,cap]
    | cons j r ih =>
      simp only [vol,cap,List.map_cons,List.sum_cons] at *
      rw [ih,min_comm j a]
      omega
  induction x with
  | nil => induction y <;> simp_all [vol,cap]
  | cons a x ih =>
    rw [eq]
    exact congrArg (cap a y + ·) ih

theorem cap_full {l : ℕ} {x : Line} (h : peak x ≤ l) : cap l x = x.sum := by
  unfold cap
  rw [List.map_congr_left (f := fun j => min l j) (g := id) (fun a ha => min_eq_right ((mem_le ha).trans h))]
  simp

theorem cap_low {l : ℕ} {x : Line} (h : 1 ≤ l) (g : pos x) : x.length ≤ cap l x := by
  induction x with
  | nil => simp [cap]
  | cons a x ih =>
    obtain ⟨e,r⟩ := List.forall_mem_cons.mp g
    specialize ih r
    simp only [cap,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem side_bound {x y : Line} (p : pos x) (q : pos y) {a : ℕ}
    (e : a ∈ x) (f : peak y ≤ a) :
    y.sum + (x.length - 1) * y.length ≤ vol x y := by
  induction x with
  | nil => simp at e
  | cons b x ih =>
    obtain ⟨g,h⟩ := List.forall_mem_cons.mp p
    rw [show vol (b::x) y = cap b y + vol x y by rfl,List.length_cons,Nat.add_sub_cancel]
    rcases List.mem_cons.mp e with rfl|u
    · rw [cap_full f]
      apply Nat.add_le_add_left
      clear ih p e
      induction x with
      | nil => simp
      | cons z x ih =>
        obtain ⟨r,hx⟩ := List.forall_mem_cons.mp h
        rw [show vol (z::x) y = cap z y + vol x y by rfl,List.length_cons,Nat.succ_mul]
        rw [Nat.add_comm (x.length * _)]
        exact Nat.add_le_add (cap_low r q) (ih hx)
    have k := ih h u
    have hpos := List.length_pos_of_mem u
    have d : x.length * y.length = (x.length-1)*y.length+y.length := by
      rw [← Nat.succ_mul,show (x.length-1).succ=x.length by omega]
    rw [d]
    have := cap_low g q
    omega

def lines (v : ℕ) := (range (v+1)).biUnion (box v)

theorem mem_lines {x : Line} {v : ℕ} :
    x ∈ lines v ↔ x.length ≤ v ∧ pos x ∧ ∀ j ∈ x, j ≤ v := by
  simp [lines,mem_box]

theorem line_of_sum {x : Line} {v : ℕ} (p : pos x) (h : x.sum ≤ v) : x ∈ lines v :=
  mem_lines.mpr ⟨(len_le p).trans h,p, fun _ hs => (mem_le hs).trans ((peak_le_sum _).trans h)⟩

def rect (v : ℕ) : Finset Pair :=
  ((lines v) ×ˢ (lines v)).filter fun p =>
    p.1 ≠ [] ∧ p.2 ≠ [] ∧ peak p.1 = peak p.2 ∧ vol p.1 p.2 = v

theorem mem_rect {x y : Line} {v : ℕ} :
    (x,y) ∈ rect v ↔ pos x ∧ pos y ∧ x ≠ [] ∧ y ≠ [] ∧ peak x = peak y ∧ vol x y = v := by
  simp only [rect,mem_filter,mem_product]
  refine ⟨fun h => ⟨(mem_lines.mp h.1.1).2.1,(mem_lines.mp h.1.2).2.1,h.2⟩,?_⟩
  rintro ⟨p,q,g,h,rfl',rfl⟩
  have hx := side_bound q p (peak_mem h) rfl'.le
  have hy := side_bound p q (peak_mem g) rfl'.ge
  rw [vol_sym] at hx
  exact ⟨⟨line_of_sum p (by omega),line_of_sum q (by omega)⟩,g,h,rfl',rfl⟩

end Canyon
