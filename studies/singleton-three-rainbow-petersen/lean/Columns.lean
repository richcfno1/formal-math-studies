import Basis

namespace Singleton

def panel (k : ℕ) (u v : Word) (i : ℤ) : Col :=
  ⟨fun j => u (i+(j.val:ℤ)*k),fun j => v (i+(j.val:ℤ)*k)⟩

def window (k : ℕ) (f : ℤ → ℕ) (s : ℤ) := ∑ i ∈ Finset.range k, f (s+i)

variable {u v : Word} {F : ℤ → Col} {k : ℕ}

theorem panelTwist (p : Period k u) (t : Period k v) : Twist k (panel k u v) := by
  intro i
  have a (w : Word) (h : Period k w) :
      (fun j : Fin 6 => w (i+k+(j.val:ℤ)*k))=rot (fun j : Fin 6 => w (i+(j.val:ℤ)*k)) := by
    funext j
    fin_cases j <;> simp [rot] <;> ring_nf
    simpa [mul_comm] using h i
  simp only [panel,turn,a u p,a v t]

theorem onGraph (h : Dominating k u v) : Legal k (panel k u v) := by
  obtain ⟨p,t,d⟩ := h
  have s := panelTwist p t
  refine ⟨s,?_⟩
  intro i
  have q : (panel k u v (i-k)).y=rev (panel k u v i).y := by
    have a := s (i-k)
    rw [sub_add_cancel] at a
    rw [a]
    exact (rev_rot _).symm
  constructor
  · intro j
    rw [←q,←show (panel k u v (i+k)).y=rot (panel k u v i).y from congrArg Col.y (s i)]
    simp only [panel]
    rw [show i-k+(j.val:ℤ)*k=i+(j.val:ℤ)*k-k by ring,
        show i+k+(j.val:ℤ)*k=i+(j.val:ℤ)*k+k by ring]
    exact (d _).2
  intro j
  simp only [panel]
  rw [show i-1+(j.val:ℤ)*k=i+(j.val:ℤ)*k-1 by ring,
      show i+1+(j.val:ℤ)*k=i+(j.val:ℤ)*k+1 by ring]
  exact (d _).1

theorem flat (h : Legal k F) :
    ∃ u v, Dominating k u v ∧ panel k u v=F := by
  obtain ⟨p,d⟩ := h
  let u : Word := fun i => (F i).x 0
  let v : Word := fun i => (F i).y 0
  have e (i : ℤ) : F (i+6*k)=F i := by
    rw [show i+6*k=i+k+k+k+k+k+k by omega,p,p,p,p,p,p,six]
  have a : Period k u := fun i => by simp [u,e i]
  have b : Period k v := fun i => by simp [v,e i]
  have y (i : ℤ) : v (i-k)=rev (F i).y 0 := by
    have s := p (i-k)
    rw [sub_add_cancel] at s
    rw [s]
    dsimp [v,turn]
    rw [rev_rot]
  have t : Dominating k u v := by
    refine ⟨a,b,fun i => ⟨((d i).2 0),?_⟩⟩
    rw [y,show v (i+k)=rot (F i).y 0 by dsimp [v]; rw [p]; rfl]
    exact ((d i).1 0)
  refine ⟨u,v,t,?_⟩
  funext i
  have z (j : Fin 6) :
      u (i+(j.val:ℤ)*k)=(F i).x j ∧ v (i+(j.val:ℤ)*k)=(F i).y j := by
    fin_cases j <;> norm_num [u,v]
    · rw [p]; exact ⟨rfl,rfl⟩
    · rw [show i+2*k=i+k+k by omega,p,p]; exact ⟨rfl,rfl⟩
    · rw [show i+3*k=i+k+k+k by omega,p,p,p]; exact ⟨rfl,rfl⟩
    · rw [show i+4*k=i+k+k+k+k by omega,p,p,p,p]; exact ⟨rfl,rfl⟩
    · rw [show i+5*k=i+k+k+k+k+k by omega,p,p,p,p,p]; exact ⟨rfl,rfl⟩
  unfold panel
  rw [show (fun j : Fin 6 => u (i+(j.val:ℤ)*k))=(F i).x by funext j; exact (z j).1,
      show (fun j : Fin 6 => v (i+(j.val:ℤ)*k))=(F i).y by funext j; exact (z j).2]

set_option maxHeartbeats 700000 in
theorem count (k : ℕ) (u v : Word) :
    weight k u v=window k (fun i => cost (panel k u v i)) 0 := by
  unfold weight window
  rw [show 6*k=5*k+k by omega,Finset.sum_range_add,show 5*k=4*k+k by omega,Finset.sum_range_add,show 4*k=3*k+k by omega,
    Finset.sum_range_add,show 3*k=2*k+k by omega,Finset.sum_range_add,
    show 2*k=k+k by omega,Finset.sum_range_add]
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [cost,panel,total,add_comm,add_assoc,add_left_comm,two_mul]
  rw [show (i:ℤ)+3*k=k+(k+(k+i:ℤ)) by omega,show (i:ℤ)+4*k=k+(k+(k+(k+i:ℤ))) by omega,
      show (i:ℤ)+5*k=k+(k+(k+(k+(k+i:ℤ)))) by omega]

theorem columns {m : ℕ} :
    Attains k m ↔ ∃ g, Legal k g ∧ window k (fun i => cost (g i)) 0=m := by
  constructor
  · rintro ⟨x,y,d,rfl⟩
    exact ⟨_,onGraph d,(count _ _ _).symm⟩
  rintro ⟨g,h,rfl⟩
  obtain ⟨x,y,d,rfl⟩ := flat h
  exact ⟨x,y,d,count _ _ _⟩

end Singleton
