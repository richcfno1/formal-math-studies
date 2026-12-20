import Shapes

open Finset
namespace Canyon

def strips (l n : ℕ) := (lines n).filter fun x => cost l x = n
def ways (l n : ℕ) := (strips l n).card

theorem cost_eq (l : ℕ) (x : Line) : cost l x = x.sum + cap l x := by
  simp [cost,cap,List.sum_map_add]

theorem mem_strips {l n : ℕ} {x : Line} : x ∈ strips l n ↔ pos x ∧ cost l x = n := by
  rw [strips,mem_filter]
  exact ⟨fun h => ⟨(mem_lines.mp h.1).2.1,h.2⟩,fun ⟨p,g⟩ => ⟨line_of_sum p
    (by rw [cost_eq] at g; omega),g⟩⟩

theorem ways_zero (l : ℕ) : ways l 0 = 1 := by
  have e : strips l 0 = {[]} := by
    ext x
    cases x with
    | nil => simp [mem_strips,cost,pos]
    | cons a x =>
      simp [mem_strips,cost,pos]
      omega
  simp [ways,e]

def choices (l n : ℕ) := (Icc 1 n).filter fun j => j+min l j ≤ n

theorem split_strips (l n : ℕ) (h : 0 < n) :
    strips l n = (choices l n).biUnion fun j =>
      (strips l (n-(j+min l j))).image (List.cons j) := by
  ext x
  rw [mem_strips,mem_biUnion]
  cases x with
  | nil => simp [cost,h.ne]
  | cons a x =>
    simp only [pos, List.forall_mem_cons,show cost l (a::x) = a+min l a + cost l x by rfl,
      choices,mem_filter,mem_Icc,mem_image,mem_strips,List.cons.injEq]
    constructor
    · rintro ⟨⟨g,r⟩,w⟩
      exact ⟨a,⟨⟨g,by omega⟩,by omega⟩,x,⟨r,by omega⟩,rfl,rfl⟩
    rintro ⟨_,⟨⟨g,_⟩,e⟩,_,⟨r,w⟩,rfl,rfl⟩
    exact ⟨⟨g,r⟩,by omega⟩

theorem split_ways (l n : ℕ) (h : 0 < n) :
    ways l n = ∑ j ∈ choices l n, ways l (n-(j+min l j)) := by
  unfold ways
  rw [split_strips l n h,card_biUnion]
  · exact sum_congr rfl fun j _ => card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro x hx gx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,e⟩ := mem_image.mp gx
  exact ne (List.cons.inj e.symm).1

theorem choices_zero (n : ℕ) : choices 0 n = Ico 1 (n+1) := by
  ext j; simp [choices]

theorem choices_one (n : ℕ) : choices 1 n = Ico 1 n := by
  ext j; simp [choices]; omega

theorem choices_two (n : ℕ) : choices 2 (n+2) = insert 1 (Ico 2 (n+1)) := by
  ext j; simp [choices]; omega

theorem sum_rev (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    (∑ j ∈ Ico a b, f (b-1-j)) = ∑ j ∈ range (b-a), f j := by
  exact sum_bij' (fun j _ => b-1-j) (fun j _ => b-1-j)
    (by intro j e; rw [mem_range]; rw [mem_Ico] at e; omega)
    (by intro j e; rw [mem_Ico]; rw [mem_range] at e; omega)
    (by intro j e; rw [mem_Ico] at e; omega)
    (by intro j e; rw [mem_range] at e; omega)
    (by intros; rfl)

theorem ways0 (n : ℕ) : ways 0 (n+1) = ∑ j ∈ range (n+1), ways 0 j := by
  rw [split_ways _ _ (by omega),choices_zero]
  simpa using sum_rev (ways 0) (show 1 ≤ n+1+1 by omega)

theorem ways1 (n : ℕ) : ways 1 (n+1) = ∑ j ∈ range n, ways 1 j := by
  rw [split_ways _ _ (by omega),choices_one]
  have u := sum_rev (ways 1) (show 1 ≤ n+1 by omega)
  rw [Nat.add_sub_cancel] at u
  rw [← u]
  apply sum_congr rfl
  intro j g
  rw [mem_Ico] at g
  congr 1
  omega

theorem ways2 (n : ℕ) :
    ways 2 (n+3) = ways 2 (n+1) + ∑ j ∈ range n, ways 2 j := by
  rw [split_ways _ _ (by omega),choices_two (n+1),sum_insert (by simp)]
  have u := sum_rev (ways 2) (show 2 ≤ n+2 by omega)
  rw [show n+2-2=n by omega] at u
  rw [← u,show n+3-(1+min 2 1)=n+1 by omega]
  congr 1
  apply sum_congr rfl
  intro j g
  rw [mem_Ico] at g
  congr 1
  omega

theorem comp (n : ℕ) : ways 0 (n+1) = 2^n := by
  induction n with
  | zero => simp [ways0,ways_zero]
  | succ n ih =>
    rw [ways0,sum_range_succ,← ways0,ih,pow_succ]
    omega

theorem first (n : ℕ) : ways 1 (n+2) = ways 1 (n+1) + ways 1 n := by
  rw [ways1,sum_range_succ,← ways1]

theorem second (n : ℕ) :
    ways 2 (n+4) + ways 2 (n+1) = ways 2 (n+3) + ways 2 (n+2) + ways 2 n := by
  rw [ways2 (n+1),ways2 n,sum_range_succ,show n+1+1=n+2 by rfl]
  omega

theorem initials : ways 1 1 = 0 ∧ ways 2 1 = 0 ∧ ways 2 2 = 1 ∧ ways 2 3 = 0 := by
  have u : ways 2 1 = 0 := by
    rw [split_ways 2 1 (by omega),show choices 2 1 = ∅ by decide,sum_empty]
  have v : ways 2 2 = 1 := by
    rw [split_ways 2 2 (by omega),show choices 2 2 = {1} by decide,sum_singleton]
    exact ways_zero _
  exact ⟨by rw [ways1,sum_range_zero],u,v,by rw [ways2,u,sum_range_zero,zero_add]⟩

end Canyon
