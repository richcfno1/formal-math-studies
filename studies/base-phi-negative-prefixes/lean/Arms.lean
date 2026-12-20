import Fibonacci

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


def Diffs (a b : ℤ) (f : ℕ→Bool) (s : ℕ→ℤ) := ∀ n, s (n+1)-s n=if f n then a else b

def Family (a b : ℤ) (s : ℕ→ℤ) :=
  Diffs a b F s ∨ Diffs a b G s ∨ Diffs a b H s

def arm (s : ℕ→ℤ) (r : ℤ) : Set ℤ := {N | ∃ n, N=s n+r}

def prepend (A : ℤ) (s : ℕ→ℤ) : ℕ→ℤ | 0 => A | n+1 => s n

def central (w : List Bool) := if 0<S w then prepend (base w) (core w) else core w

def gaps (w : List Bool) : ℕ→Bool :=
  if 0<S w then if Even (width w) then H else G else F

variable {w : List Bool} {k : ℕ} {s : ℕ→ℤ} {f : ℕ→Bool} {a b A : ℤ}

theorem core_diff (hk : width w=k+1) :
    Diffs (lucas (k+3)) (lucas (k+2)) F (core w) := by
  intro n
  rw [core_formula hk,core_formula hk]
  have h2 : lucas (k+2)=lucas (k+1)+lucas k := rfl
  have h3 : lucas (k+3)=lucas (k+2)+lucas (k+1) := rfl
  have he : beat (n+1)=beat n+(if F n then 2 else 1) := by have := beat_next n;omega
  rw [he]
  push_cast
  split_ifs <;> simp only [h3,h2] <;> ring

theorem Diffs.pre {P : Prop} [Decidable P] (hd : Diffs a b F s)
    (he : s 0=A+(if P then a else b)) : Diffs a b (if P then H else G) (prepend A s) := by
  intro n
  cases n with
  | zero => by_cases hp : P <;> simp [hp,prepend,H,G] at he ⊢ <;> simp [he]
  | succ n => split <;> exact hd n

theorem central_diff (hk : width w=k+1) :
    Diffs (lucas (k+3)) (lucas (k+2)) (gaps w) (central w) := by
  unfold gaps central
  by_cases h : 0<S w
  · rw [ite_eq_left h,ite_eq_left h,hk]
    exact (core_diff hk).pre (core_zero hk)
  rw [ite_eq_right h,ite_eq_right h]
  exact core_diff hk

theorem central_family (hk : width w=k+1) :
    Family (lucas (k+3)) (lucas (k+2)) (central w) := by
  have hh := central_diff hk
  unfold gaps at hh
  unfold Family
  split_ifs at hh <;> tauto

theorem Diffs.step_bound (hd : Diffs (lucas (k+3)) (lucas (k+2)) f s)
    (i j : ℕ) (h : i<j) : s i+3 ≤ s j := by
  have h1 := lucas_three k
  have h2 := lucas_three (k+1)
  change 3≤lucas (k+3) at h2
  have hs (n : ℕ) : s n+3≤s (n+1) := by
    have h' := hd n
    split at h' <;> omega
  have hm := strictMono_nat_of_lt_succ (f:=s) (fun n => by have := hs n;omega)
  exact (hs i).trans (hm.monotone h)

theorem Diffs.increasing (hd : Diffs (lucas (k+3)) (lucas (k+2)) f s) : StrictMono s := by
  intro i j h
  have := hd.step_bound i j h
  omega

theorem Diffs.disjoint (hd : Diffs (lucas (k+3)) (lucas (k+2)) f s)
    {r t : ℤ} (hr : r<t) (ht : t≤r+2) : Disjoint (arm s r) (arm s t) := by
  rw [Set.disjoint_left]
  rintro N ⟨i,rfl⟩ ⟨j,he⟩
  rcases lt_trichotomy i j with h|rfl|h
  · have := hd.step_bound i j h;omega
  · omega
  have := hd.step_bound j i h;omega

theorem arm_zero : arm s 0=Set.range s := by
  ext n
  simp [arm,Set.mem_range,eq_comm]

theorem arm_pre (r : ℤ) : arm (prepend A s) r=insert (A+r) (arm s r) := by
  ext n
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact Set.mem_insert _ _
    | succ j => exact Or.inr ⟨j,rfl⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact ⟨0,rfl⟩
  exact ⟨i+1,rfl⟩

end Phi
