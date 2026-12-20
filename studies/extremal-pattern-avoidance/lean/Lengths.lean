import Meaning
namespace Patterns
open List
variable {α : Type}

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem long_member {xs : List Nat} (d : xs.Nodup) (p : ∀ i∈xs, 0<i) (u : xs≠[]) :
    ∃ i∈xs, xs.length≤i := by
  apply Classical.byContradiction
  intro neg
  have n : (0::xs).Nodup :=
    nodup_cons.mpr ⟨fun h => Nat.lt_irrefl 0 (p 0 h),d⟩
  have z : 0<xs.length := by cases xs <;> simp_all
  have v : 0::xs ⊆ range xs.length := by
    intro i h
    rw [mem_range]
    rcases mem_cons.mp h with rfl|t
    · exact z
    · exact Nat.lt_of_not_ge (fun l => neg ⟨i,t,l⟩)
  have h := n.length_le_of_subset v
  simp at h;omega

theorem min_sum {xs : List Nat} (d : xs.Nodup) (p : ∀ i∈xs, 0<i) :
    tri xs.length≤xs.sum := by
  by_cases g : xs=[]
  · subst xs;simp [tri]
  obtain ⟨i,h,t⟩ := long_member d p g
  obtain ⟨l,r,rfl⟩ := append_of_mem h
  have a : l++r <+ l++i::r := Sublist.append (Sublist.refl _) ((Sublist.refl r).cons i)
  have b := min_sum (d.sublist a) (fun j hj => p j (a.subset hj))
  rw [show (l++i::r).length=(l++r).length+1 by simp;omega,tri]
  simp only [length_append,length_cons,sum_append,sum_cons] at t b ⊢
  omega
termination_by xs.length
decreasing_by subst xs;simp

theorem loose_min (xs : List Nat) (p : ∀ i∈xs, 0<i) : xs.length≤xs.sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := ih (fun j t => p j (mem_cons_of_mem _ t))
    have g := p i (mem_cons_self ..)
    rw [length_cons,sum_cons];omega

def delta (s : Bool) := if s then 2 else 1
def sizeAt (s : Bool) (i : Nat) := if s then i+3 else 1
def sizes (s : Bool) (q : Nat) := (range q).map (sizeAt s)
def width (s : Bool) (q : Nat) := (sizes s q).sum
def cap (s : Bool) (q : Nat) := 1+2*delta s+width s q

theorem width_step (s : Bool) (t : Nat) : width s (t+1)=width s t+sizeAt s t := by
  simp [width,sizes,range_succ]

theorem cap_grows (s : Bool) (t : Nat) : cap s t<cap s (t+1) := by
  rw [cap,cap,width_step]
  cases s <;> simp [sizeAt]

theorem cap_strict (q : Nat) : cap true q=tri (q+2)+2 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    unfold cap at *
    rw [width_step,show q+1+2=q+2+1 from rfl,tri]
    simp only [sizeAt,ite_true]
    omega

theorem cap_loose (q : Nat) : cap false q=q+3 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    unfold cap at *
    rw [width_step]
    have e : sizeAt false q=1 := rfl
    omega

theorem short_cap (s : Bool) (q : Nat) : 3≤cap s q := by
  have u : 1≤delta s := by cases s <;> decide
  unfold cap
  omega

theorem lengths_distinct {s : Bool} {xs : List (List α)} (a : α)
    (h : Legal s xs) (u : ∀ z∈xs, ∀ b∈z, b=a) (g : s=true) :
    (xs.map length).Nodup := by
  apply (unique_image (h.2 g) length).mpr
  intro x hx y hy e
  exact (eq_replicate_of_mem (u x hx)).trans
    (by rw [e];exact (eq_replicate_of_mem (u y hy)).symm)

theorem length_min {s : Bool} {x y : List α} {zs : List (List α)}
    (h : Legal s (x::y::zs)) (a : α) (u : ∀ z∈x::y::zs, ∀ b∈z, b=a) :
    cap s zs.length < (x++y++y++zs.flatten++x).length := by
  have p : ∀ i∈(x::y::zs).map length, 0<i := by
    intro i t
    obtain ⟨v,hv,rfl⟩ := mem_map.mp t
    exact length_pos_iff.mpr (h.1 v hv)
  have f : 0<x.length := p _ (by simp)
  have g : 0<y.length := p _ (by simp)
  simp only [length_append,length_flatten]
  cases s with
  | false =>
    rw [cap_loose]
    have m := loose_min _ p
    simp only [length_map,length_cons,map_cons,sum_cons] at m
    omega
  | true =>
    rw [cap_strict]
    have d := lengths_distinct a h u rfl
    have m := min_sum d p
    simp only [length_map,length_cons,map_cons,sum_cons] at m
    change tri (zs.length+2) ≤ _ at m
    have e : x.length≠y.length := by
      simp only [map_cons,nodup_cons,mem_cons,not_or] at d
      exact d.1.1
    omega
end Patterns
