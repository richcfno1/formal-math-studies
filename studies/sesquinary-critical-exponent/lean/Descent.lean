import Digits
namespace SQ

/-- m agreements at distance p. The whole factor has length m+p. -/
def Agree (w : Word) (i p m : ℕ) : Prop :=
  ∀ j, j < m → w (i+j) = w (i+j+p)

theorem Agree.cut {w : Word} {i p m k : ℕ} (h : Agree w i p m)
    (hk : k ≤ m) : Agree w i p k := fun j hj => h j (by omega)

theorem Agree.edge {w : Word} {i p m a : ℕ} (h : Agree w i p m)
    (hl : i ≤ a) (hu : a+1 < i+m) :
    (w a = w (a+1) ↔ w (a+p) = w (a+p+1)) := by
  have f := h (a-i) (by omega)
  have g := h (a+1-i) (by omega)
  rw [show i+(a-i)=a by omega] at f
  rw [show i+(a+1-i)=a+1 by omega, show a+1+p=a+p+1 by omega] at g
  rw [f,g]

theorem t_equal (n : ℕ) (hn : n%3=0) : t n = t (n+1) := by
  rw [t_rule n,t_rule (n+1),ite_eq_right (by omega),ite_eq_right (by omega)]
  congr 1
  omega

theorem t_different (n : ℕ) (hn : n%9=1 ∨ n%9=5) : t n ≠ t (n+1) := by
  have h : 2*(n+1)/3=2*n/3+1 := by omega
  have j : 2*n/3%3=0 := by omega
  rw [t_rule n,t_rule (n+1),h,← t_equal (2*n/3) j]
  split <;> split <;> first | omega | simp

theorem x_equal (n : ℕ) (hn : n%9=2) : X n = X (n+1) := by
  rw [x_rule n,x_rule (n+1),ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [show (n+1)/3=n/3+1 by omega]
  exact t_equal (n/3) (by omega)

theorem x_different (n : ℕ) (hn : n%3≠2) : X n ≠ X (n+1) := by
  rw [x_rule n,x_rule (n+1),show (n+1)/3=n/3 by omega]
  split <;> split <;> first | omega | simp

theorem interval_residue (i u : ℕ) (h : u < 9) :
    ∃ a, i ≤ a ∧ a ≤ i+8 ∧ a%9=u := by
  by_cases c : i%9 ≤ u
  · exact ⟨9*(i/9)+u,by omega,by omega,by omega⟩
  · exact ⟨9*(i/9+1)+u,by omega,by omega,by omega⟩

theorem t_short {i p m : ℕ} (h : Agree t i p m) (hp : p%3≠0) : m ≤ 9 := by
  by_contra! bad
  obtain ⟨a,ha,he,hr⟩ := interval_residue i
    (((if p%3=1 then 1 else 5) + 9 - p%9)%9) (by omega)
  exact (t_different (a+p) (by split at hr <;> omega))
    ((h.edge ha (by omega)).mp (t_equal _ (by split at hr <;> omega)))

theorem x_short {i p m : ℕ} (h : Agree X i p m) (hp : p%3≠0) : m ≤ 9 := by
  by_contra! bad
  obtain ⟨a,ha,he,hr⟩ := interval_residue i 2 (by decide)
  exact x_different _ (by omega : (a+p)%3≠2)
    ((h.edge ha (by omega)).mp (x_equal _ hr))

theorem t_down {i p m : ℕ} (h : Agree t i (3*p) m) :
    Agree t (2*i/3) (2*p) ((2*m+1)/3) := by
  intro j hj
  let k := 2*i/3+j
  let a := max i ((3*k+1)/2)
  have l : i ≤ a := le_max_left .. 
  have u : a < i+m := by unfold a k; omega
  have d : 2*a/3=k := by unfold a k; omega
  have q := h (a-i) (by omega)
  rw [show i+(a-i)=a by omega,t_rule a,t_rule (a+3*p),d,
    show 2*(a+3*p)/3=k+2*p by omega,show (a+3*p)%3=a%3 by omega] at q
  split at q <;> simpa [k] using q

theorem x_down {i p m : ℕ} (h : Agree X i (3*p) m) :
    Agree t (i/3) p ((m+2)/3) := by
  intro j hj
  let k := i/3+j
  let a := max i (3*k)
  have l : i ≤ a := le_max_left ..
  have u : a < i+m := by unfold a k; omega
  have d : a/3=k := by unfold a k; omega
  have q := h (a-i) (by omega)
  rw [show i+(a-i)=a by omega,x_rule a,x_rule (a+3*p),d,
    show (a+3*p)/3=k+p by omega,show (a+3*p)%3=a%3 by omega] at q
  split at q <;> simpa [k] using q

end SQ
