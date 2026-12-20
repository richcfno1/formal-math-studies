import Pruning

open Finset
namespace Fried

variable {n m i : ℕ} {a : Vec}

/-- The public algorithm, with an empty row before the forced first step.
At every tie any maximizing retained index can be chosen. -/
def run : ℕ → Vec → Prop
  | 0, a => a=0
  | n+1, b => ∃ a i, run n a ∧ pick n 0 a i ∧ b=bump a i

/-- The score recorded alongside the chosen vector by the algorithm. -/
def output (n : ℕ) (a : Vec) (s : ℕ) :=
  run n a ∧ s=(P n).coeff a

theorem initial : run 1 a ↔ a=Finsupp.single 0 1 := by
  constructor
  · intro h
    obtain ⟨b,i,hb,hi,rfl⟩ := h
    have hb' : b=0 := hb
    have hi' : i=0 := Nat.eq_zero_of_le_zero hi.1.1
    simp [hb',hi',bump]
  · rintro rfl
    rw [run]
    refine ⟨0,0,rfl,⟨by simp [eligible],?_⟩,by simp [bump]⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi.1]

theorem initial_score : (P 1).coeff (Finsupp.single 0 1)=1 := by
  simp [P,row, MvPolynomial.coeff_X]

theorem transfer (h : feasible n 1 a) : feasible (n+1) 0 a := by
  rw [← positive_iff,advance]
  exact (positive_iff ..).mpr h

theorem run_spec (h : run n a) :
    feasible n 0 a ∧ best n 0 a ∧ descending a := by
  induction n generalizing a with
  | zero =>
    have : a=0 := h
    subst a
    exact ⟨base_feasible,zero_best,by simp [descending]⟩
  | succ n ih =>
    obtain ⟨b,i,hb,hi,rfl⟩ := h
    obtain ⟨ha,ho,hd⟩ := ih hb
    obtain ⟨hf,hm,hs⟩ := picked ha ho hd hi
    exact ⟨transfer hf,fun c => by rw [advance,advance];exact hm c, hs⟩

theorem zero_padding (h : run n a) : ∀ j, n ≤ j → a j=0 := by
  cases n with
  | zero =>
    have : a=0 := h
    simp [this]
  | succ n =>
    have hp := (positive_iff ..).mpr (run_spec h).1
    rw [advance] at hp
    exact fun j hj => (support n 1 a hp).1 j hj

theorem always_moves (h : run n a) : ∃ i, pick n 0 a i ∧ run (n+1) (bump a i) := by
  obtain ⟨ha,_,hd⟩ := run_spec h
  obtain ⟨i,hi⟩ := can_pick ha hd
  exact ⟨i,hi,a,i,h,hi,rfl⟩

theorem exists_run (n : ℕ) : ∃ a, run n a := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨i,_,hi⟩ := always_moves ha
    exact ⟨_,hi⟩

theorem maximal (h : run n a) (b : Vec) : (P n).coeff b ≤ (P n).coeff a := by
  rw [← actual,← actual]
  exact (run_spec h).2.1 b

theorem conjecture (n : ℕ) :
    (∃ a s, output n a s) ∧
    ∀ a s, output n a s → IsGreatest (Set.range (P n).coeff) s := by
  obtain ⟨b,hb⟩ := exists_run n
  refine ⟨⟨b,_,hb,rfl⟩,?_⟩
  rintro a s ⟨ha,rfl⟩
  refine ⟨⟨a,rfl⟩,?_⟩
  rintro _ ⟨c,rfl⟩
  exact maximal ha c

/-- For the extension with arbitrary multiplicity of the last factor,
all maxima can be reached by unpruned greedy steps. -/
def continuation (n : ℕ) : ℕ → Vec → Prop
  | 0, a => best n 0 a
  | m+1,b => ∃ a i, continuation n m a ∧ i ≤ n ∧ b=bump a i ∧
      ∀ j, j ≤ n → C n (m+1) (bump a j) ≤ C n (m+1) b

theorem best_feasible (h : best n m a) : feasible n m a := by
  have hn : ∃ b, feasible n m b := by
    clear h
    induction m with
    | zero =>
      obtain ⟨x,hx⟩ := exists_run n
      exact ⟨x,(run_spec hx).1⟩
    | succ m ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨_,feasible_bump hx (le_refl n)⟩
  obtain ⟨b,hb⟩ := hn
  exact (positive_iff ..).mp (lt_of_lt_of_le ((positive_iff ..).mpr hb) (h b))

theorem all_best (n m : ℕ) (a : Vec) : continuation n m a ↔ best n m a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    constructor
    · rintro ⟨b,i,hb,_,rfl,hg⟩
      have ho := (ih b).mp hb
      exact greedy (best_feasible ho) ho hg
    · intro ho
      obtain ⟨b,hb⟩ : ∃ b, best n m b := by
        clear ho ih
        induction m with
        | zero =>
          obtain ⟨x,hx⟩ := exists_run n
          exact ⟨x,(run_spec hx).2.1⟩
        | succ m ih' =>
          obtain ⟨x,hx⟩ := ih'
          obtain ⟨i,_,hi⟩ := exists_max_image (range (n+1)) (fun i => C n (m+1) (bump x i))
            ⟨0,mem_range.mpr (by omega)⟩
          exact ⟨_,greedy (best_feasible hx) hx (fun j hj => hi j (mem_range.mpr (by omega)))⟩
      obtain ⟨i,c,hi,he,_,hc,_⟩ := backward (best_feasible hb) hb ho
      exact ⟨c,i,(ih c).mpr hc,hi,he,fun _ _ => ho _⟩

end Fried
