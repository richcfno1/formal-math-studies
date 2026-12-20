import Decode

namespace Borders
open Finset
open scoped Classical

def lost (l r : Word) (a b : Nat) :=
  (decide (a+b=2) && same l r).toNat

def lastCrop (r : Word) (b i : Nat) := !(crop r b i)

def allow (a b j : Nat) := decide ((j+a+b)%2=1)

def gained (l r : Word) (a b : Nat) :=
  ends (crop l a) (lastCrop r b) (allow a b) 4

variable {w v : Word} {n m a b d i j : Nat}

theorem Cut.right_read (h : Cut w n v m a b) (t : i<n) :
    rhs w n i=lastCrop (rhs v m) b i := by
  have := h.left
  have := h.right
  have := h.size
  rw [rhs,h.read _ (by omega),lastCrop,crop,crop,mu,mu,
    show (n-1-i+a)/2=m-1-(i+b)/2 by omega]
  unfold rhs
  split <;> split <;> first | rfl | exact (Bool.not_not _).symm | omega

theorem Cut.elim_even (h : Cut w n v m a b) (hn : 12≤n) :
    ((periods w n).filter (fun d => d%2=0)).card + lost v (rhs v m) a b = count v m := by
  have := h.left
  have := h.right
  have := h.size
  have e : ((periods v m).filter (fun d => 2*d<n)).card =
      ((periods w n).filter (fun d => d%2=0)).card := by
    refine card_bij' (fun d _ => 2*d) (fun j _ => j/2) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_filter,mem_periods] at hi ⊢
      exact ⟨⟨by omega,hi.2,(h.even hi.2).mpr hi.1.2.2⟩,by omega⟩
    · intro j hj
      rw [mem_filter,mem_periods] at hj ⊢
      have g := hj.1.2.2
      rw [show j=2*(j/2) by omega] at g
      exact ⟨⟨by omega,by omega,(h.even (by omega)).mp g⟩,by omega⟩
    · intro i _; omega
    · intro j hj
      rw [mem_filter] at hj
      omega
  have q (d : Nat) :
      (d ∈ periods v m ∧ ¬2*d<n) ↔ (a+b=2 ∧ v 0=v (m-1)) ∧ d=m-1 := by
    rw [mem_periods]
    constructor
    · rintro ⟨⟨l,u,p⟩,t⟩
      have g := p 0 (by omega)
      rw [Nat.zero_add,show d=m-1 by omega] at g
      exact ⟨⟨by omega,g⟩,by omega⟩
    · rintro ⟨⟨l,u⟩,rfl⟩
      refine ⟨⟨by omega,by omega,?_⟩,by omega⟩
      intro i hi
      rwa [show i=0 by omega,Nat.zero_add]
  have u : ((periods v m).filter (fun d => ¬2*d<n)).card = lost v (rhs v m) a b := by
    by_cases z : a+b=2 ∧ v 0=v (m-1)
    · have g : (periods v m).filter (fun d => ¬2*d<n) = {m-1} := by
        ext d
        rw [mem_filter,q,and_iff_right z,mem_singleton]
      rw [g]
      simp [lost,same,rhs,z.1,z.2]
    · have g : (periods v m).filter (fun d => ¬2*d<n) = ∅ := by
        ext d
        rw [mem_filter,q]
        simp [z]
      rw [g]
      simp [lost,same,rhs]
      grind
  rw [←e,←u,card_filter_add_card_filter_not]
  rfl

theorem Cut.elim_odd (h : Cut w n v m a b) (hn : 12≤n) (g : Near w n) (l : Long w n) :
    ((periods w n).filter (fun d => ¬d%2=0)).card = gained v (rhs v m) a b := by
  have := h.size
  rw [gained,←ends_congr (allow a b)
    (show ∀ i<4, w i=crop v a i from fun i hi => h.read i (by omega))
    (show ∀ i<4, rhs w n i=lastCrop (rhs v m) b i from fun _ hi => h.right_read (by omega))]
  apply count_ends _ _ (by omega)
  intro d
  rw [mem_filter,mem_periods,allow,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e,t,p⟩,f⟩
    exact ⟨e,t,p,odd_short g hn l p f,by omega⟩
  · rintro ⟨e,t,p,_,f⟩
    exact ⟨⟨e,t,p⟩,by omega⟩

theorem Cut.balance (h : Cut w n v m a b) (hn : 12≤n) (g : Near w n) (l : Long w n) :
    count w n + lost v (rhs v m) a b = count v m + gained v (rhs v m) a b := by
  have u := h.elim_even hn
  have q := h.elim_odd hn g l
  have f := card_filter_add_card_filter_not (s:=periods w n) (fun d => d%2=0)
  unfold count at *
  omega

end Borders
