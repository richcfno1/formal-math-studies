import Filtered

noncomputable section
namespace SQ
open Finset

def read : ℕ → Word → List Bool
  | 0, _ => []
  | n+1, u => u 0 :: read n (fun j => u (j+1))

theorem read_congr {u v : Word} {l : ℕ} (e : ∀ j, j < l → u j=v j) : read l u=read l v := by
  induction l generalizing u v with
  | zero => rfl
  | succ l ih =>
    rw [read,read,e 0 (by omega), ih (u:=fun j => u (j+1)) (v:=fun j => v (j+1))
      (fun j hj => e (j+1) (by omega))]

theorem read_neg (l : ℕ) (u : Word) : read l (neg u) = (read l u).map Bool.not := by
  induction l generalizing u with
  | zero => rfl
  | succ l ih =>
    rw [read,read,List.map_cons,← ih]
    rfl

def test (b : List Bool) : Test := fun u => if read b.length u = b then 1 else 0

theorem test_local (b : List Bool) : Local (test b) b.length := by
  constructor
  · intro u
    unfold test
    split <;> simp
  · intro u v e
    unfold test
    rw [read_congr e]

theorem test_integral (b : List Bool) : Integral (test b) := by
  intro u
  unfold test
  split
  · exact ⟨1,Nat.cast_one⟩
  · exact ⟨0,Nat.cast_zero⟩

theorem twice (b : List Bool) : (b.map Bool.not).map Bool.not = b := by
  induction b with
  | nil => rfl
  | cons a b ih => rw [List.map_cons,List.map_cons,Bool.not_not,ih]

theorem test_swap (b : List Bool) : test (b.map Bool.not) = swap (test b) := by
  funext u
  have e : read b.length u = b.map Bool.not ↔ (read b.length u).map Bool.not = b := by
    constructor
    · intro h
      rw [h,twice]
    · intro h
      exact (twice _).symm.trans (congrArg (List.map Bool.not) h)
  simp only [swap,test,List.length_map,read_neg,e]

def count (w : Word) (b : List Bool) (p d N : ℕ) : ℕ :=
  ((range N).filter (fun i => read b.length (tail w (p*i+d)) = b)).card

def density (w : Word) (b : List Bool) (p d N : ℕ) : ℝ := (count w b p d N:ℝ)/N

def freq (w : Word) (b : List Bool) := μ w (test b)

theorem density_rate (w : Word) (b : List Bool) (p : ℕ) :
    density w b p = rate (test b) w p := by
  funext d N
  simp [density,count,rate,meas,test,Finset.sum_boole]

theorem direct_count (w : Word) (b : List Bool) (N : ℕ) :
    count w b 1 0 N = ((range N).filter fun i =>
      read b.length (fun j => w (i+j)) = b).card := by
  simp [count]
  rfl

theorem all_coprime (x : Bool) (b : List Bool) {p : ℕ} (hp : Nat.Coprime 3 p) :
    Uniform (density (seq x) b p) (freq (seq x) b) := by
  rw [density_rate]
  exact (system_seq x).uniform (test_local b) hp

theorem complement (x : Bool) (b : List Bool) :
    freq (seq x) (b.map Bool.not) = freq (seq x) b := by
  rw [freq,freq,test_swap]
  exact ((system_seq x).uniform_one (test_local b)).2

theorem arithmetic (x : Bool) (b : List Bool) (p d : ℕ) (hp : 0 < p) :
    ∃ a : ℕ, Uniform (fun u => density (seq x) b p (p*u+d)) (a/↑(3*den b.length:ℕ)) ∧
      Uniform (fun u => density (seq x) (b.map Bool.not) p (p*u+d)) (a/↑(3*den b.length:ℕ)) := by
  obtain ⟨c,⟨a,ha⟩,u,v⟩ := all_steps hp (test b) (test_local b) (test_integral b) x d
  have hn : (↑(3*den b.length:ℕ):ℝ) ≠ 0 := by
    have := den_pos b.length
    positivity
  refine ⟨a,?_⟩
  rw [density_rate,density_rate,test_swap,ha,mul_div_cancel_left₀ _ hn]
  exact ⟨u,v⟩

end SQ
