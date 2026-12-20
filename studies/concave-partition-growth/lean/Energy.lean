import Chain

noncomputable section
namespace ConeCount
open Finset

variable {e : Edge} {l : Chain} {n i : ℕ}

def mass (l : Chain) := ∑ i ∈ range (width l), path l i

def energy : ℕ → Chain → ℕ
  | _, [] => 0
  | x,e::t => (x+e.1)*e.2 + energy (x+e.1) t

theorem energy_shift (x : ℕ) (l : Chain) :
    energy x l = x*height l + energy 0 l := by
  induction l generalizing x with
  | nil => simp [height,energy]
  | cons e t ih =>
    rw [energy,energy,height,ih (x+_),ih (0+_)]
    ring

theorem rise_basic (v : Valid e) (h : i < e.1) : 0 < rise e i ∧ rise e i ≤ e.2 := by
  obtain ⟨u,w⟩ := rise_bounds v h.le
  constructor
  · by_contra! a
    rw [show rise e i=0 by omega] at u
    nlinarith [Nat.mul_lt_mul_of_pos_right h v.2]
  by_contra! a
  have t := Nat.mul_le_mul_right e.1 (show e.2+1 ≤ rise e i by omega)
  nlinarith

theorem rise_pair (v : Valid e) (h : i < e.1) :
    e.2 ≤ rise e i + rise e (e.1-1-i) := by
  have a := (rise_bounds v h.le).1
  have b := (rise_bounds v (show e.1-1-i ≤ e.1 by omega)).1
  have w : (e.1-1-i)+i+1=e.1 := by omega
  have f := congrArg (fun t => t * e.2) w
  apply le_of_mul_le_mul_right _ v.1
  nlinarith

theorem triangle (v : Valid e) :
    e.1 * e.2 ≤ 2 * ∑ i ∈ range e.1, rise e i ∧
    (∑ i ∈ range e.1, rise e i) ≤ e.1*e.2 := by
  have u := sum_le_sum (s := range e.1) (fun i h => rise_pair v (mem_range.mp h))
  have w := sum_le_sum (s := range e.1) (fun i h => (rise_basic v (mem_range.mp h)).2)
  rw [sum_add_distrib,sum_range_reflect (rise e)] at u
  simp only [sum_const,card_range,smul_eq_mul] at u w
  exact ⟨by omega,w⟩

theorem mass_cons (e : Edge) (l : Chain) :
    mass (e::l) = e.1 * height l + (∑ i ∈ range e.1, rise e i) + mass l := by
  rw [mass,width,sum_range_add]
  have g : (∑ i ∈ range e.1, path (e::l) i) =
      ∑ i ∈ range e.1, (height l + rise e i) := by
    apply sum_congr rfl
    intro i hi
    rw [path,ite_eq_left (mem_range.mp hi)]
  rw [g,sum_add_distrib,sum_const,card_range,smul_eq_mul,mass]
  simp only [path_shift]

theorem comparison (g : Good l) :
    mass l ≤ energy 0 l ∧ energy 0 l ≤ 2*mass l := by
  induction l with
  | nil => simp [mass,width,energy]
  | cons e t ih =>
    obtain ⟨a,b,_⟩ := good_cons.mp g
    obtain ⟨u,v⟩ := ih b
    obtain ⟨r,s⟩ := triangle a
    rw [mass_cons,energy,zero_add,energy_shift e.1]
    omega

theorem path_pos (g : Good l) (h : i < width l) : 0 < path l i := by
  induction l generalizing i with
  | nil => simp [width] at h
  | cons e t ih =>
    obtain ⟨a,b,_⟩ := good_cons.mp g
    rw [path]
    split
    · rename_i l
      exact Nat.add_pos_right _ (rise_basic a l).1
    rw [width] at h
    exact ih b (by omega)

theorem width_le (g : Good l) : width l ≤ mass l := by
  have e := sum_le_sum (s := range (width l))
    (fun i h => Nat.succ_le_of_lt (path_pos g (mem_range.mp h)))
  simpa [mass] using e

theorem height_le (g : Good l) : height l ≤ mass l := by
  by_cases h : 0 < width l
  · rw [← path_zero g]
    exact single_le_sum (f := path l) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
  rw [← path_zero g,path_stop _ (by omega)]
  exact Nat.zero_le _

theorem edge_le (u : e ∈ l) : e.1 ≤ width l ∧ e.2 ≤ height l := by
  induction l with
  | nil => simp at u
  | cons f l ih =>
    rw [width,height]
    rcases List.mem_cons.mp u with rfl|t
    · omega
    have := ih t
    omega

theorem mass_eq {n : ℕ} (h : width l ≤ n) :
    mass l = ∑ i ∈ range n, path l i := by
  unfold mass
  exact sum_subset (range_mono h) (fun i _ u => path_stop _ (le_of_not_gt (mt mem_range.mpr u)))

def build (g : Good l) : Part (mass l) := ⟨path l,path_concave g,
  fun _ u => path_stop l ((width_le g).trans u),(mass_eq (width_le g)).symm⟩

theorem recover (p : Part n) : ∃ l : Chain, Good l ∧ path l = p.1 ∧ mass l = n := by
  obtain ⟨l,g,e⟩ := chain_exists p.2.1 (p.2.2.1 n le_rfl)
  have w : width l ≤ n := le_of_not_gt (fun h =>
    (path_pos g h).ne' (by rw [e,p.2.2.1 _ le_rfl]))
  exact ⟨l,g,e,by rw [mass_eq w,e,p.2.2.2]⟩
end ConeCount
