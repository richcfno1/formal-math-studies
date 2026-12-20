import Intermediate.IGridMiniOrdinary
import Intermediate.IGridOrdinaryBound

namespace IGrid
variable {m A h B k D : Nat} {α : Type} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}

namespace MiniRegular

variable (G : MiniRegular m A h B P mask k D) (sh : Grid.Shape m A h)

include G sh in
theorem at_weight {a d x : Nat} (lo : k≤a) (hi : a+d≤k+D) (hx : x≤A) :
    P (a+d) x = P a (spinN m (weight mask (x/6) a d) x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc,G.step _ _ (by omega) (by omega) hx,weight]
    cases hm : mask (a+d) (x/6)
    · exact ih (by omega) hx
    · rw [ite_eq_left rfl,ih (by omega) (spin_bound sh hx),spin_group]
      rfl

include G sh in
theorem move {a d u : Nat} (lo : k≤a) (hi : a+d≤k+D) (hu : u<m)
    (w : (weight mask u a d)%4 ≠ 0) :
    P a (6*u+3) ≠ P (a+d) (6*u+3) := by
  intro e
  have := sh.low
  have lim : 6*u+3≤A := by omega
  rw [G.at_weight sh lo hi lim,show (6*u+3)/6=u by omega] at e
  have h1 := G.inj _ _ _ lim (spinN_bound sh _ lim) e
  have h2 := spinN_orbit u (weight mask u a d) 0 hu
  rw [show orbit u 0 = 6*u+3 by simp [orbit],Nat.zero_add,← h1] at h2
  unfold orbit at h2
  repeat' first | omega | split at h2


end MiniRegular

theorem mini_fail (_G : MiniRegular m A h B P mask k D) (sh : Grid.Shape m A h)
    (hb : B=A*h) (i p s : Nat) (lo : k*B≤i) (hi : i+p+s ≤ (k+D+1)*B)
    (e : ∀ j, j < s → regularWord P A h (i+j) = regularWord P A h (i+p+j))
    (u d : Nat) (hu : u < m) (pe : p=B*d)
    (j : Nat) (hj : j<s) (he : A-1-(i+j)%A=6*u+3)
    (move : ∀ a, a=(i+j)/B → k≤a → a+d≤k+D → P a (6*u+3) ≠ P (a+d) (6*u+3)) :
    False := by
  have := sh.low
  have := sh.left
  have ha : 0<A := by omega
  have hh : 0<h := by omega
  have bp : 0<B := hb.symm ▸ Nat.mul_pos ha hh
  have pair := e j hj
  have mod : (i+j+p)%A=(i+j)%A := by rw [pe,hb,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have div : (i+j+p)/B = (i+j)/B+d := by rw [pe,Nat.add_mul_div_left _ _ bp]
  have lower := (Nat.le_div_iff_mul_le bp).mpr (show k*B ≤ i+j by omega)
  have upper := (Nat.div_lt_iff_lt_mul bp).mpr (show i+j+p < (k+D+1)*B by omega)
  rw [div] at upper
  apply move ((i+j)/B) rfl lower (by omega)
  have odd : (6*u+3)%2=1 := by omega
  rw [Nat.add_right_comm,regularWord,regularWord,
    Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←hb,div,mod,he,
    slot,slot,Grid.slot_odd odd,Grid.slot_odd odd,Nat.min_eq_right (by omega : 6*u+3≤A)] at pair
  exact pair

/-- For the first three displacements a single advance in the first
batch suffices. Within a row every two neighbouring groups supply one.
Near a row boundary the highest group is always active. -/
private theorem first_hit (sh : Grid.Shape m A h) (gs : MiniGuards m A mask)
    (hb : B=A*h) (i : Nat) :
    ∃ j u, j ≤ 12 ∧ u<m ∧ Grid.col A (i+j)=6*u+3 ∧ mask ((i+j)/B) u=true := by
  have := sh.low
  have := sh.min
  have := sh.high
  have := Grid.col_lt i (by omega : 0<A)
  by_cases wrap : Grid.col A i < 3
  · refine ⟨Grid.col A i+A-(6*(m-1)+3),m-1,by omega,by omega,?_,gs.top _⟩
    exact see_col (by omega) (by omega) (by omega)
  let u := min ((Grid.col A i-3)/6) (m-1)
  have best : 6*u+3 ≤ Grid.col A i ∧ u<m ∧ Grid.col A i ≤ 6*u+3+12 := by
    unfold u
    omega
  have read (v : Nat) (le : v≤u) (close : Grid.col A i ≤ 6*v+3+12)
      (on : mask (i/B) v=true) : ∃ j u, j ≤ 12 ∧ u<m ∧
      Grid.col A (i+j)=6*u+3 ∧ mask ((i+j)/B) u=true := by
    let j := Grid.col A i-(6*v+3)
    refine ⟨j,v,by omega,by omega,see_col (by omega) (by omega) (by omega),?_⟩
    have eq := (Grid.same_row (i:=i) (j:=j) (by omega : 0<A) (by omega)).1
    rw [hb,←Nat.div_div_eq_div_mul,eq,Nat.div_div_eq_div_mul,←hb]
    exact on
  by_cases active : mask (i/B) u=true
  · exact read u (by omega) (by omega) active
  have nonzero : u ≠ 0 := by intro e;rw [e,gs.first] at active;contradiction
  have small : u ≠ m-1 := by intro e;rw [e,gs.top] at active;contradiction
  have neighbour := gs.next (i/B) (u-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤u)] at neighbour
  exact read (u-1) (by omega) (by unfold u at *;omega) (neighbour.resolve_right active)

private theorem fourth_hit (sh : Grid.Shape m A h) (ha : 50 ≤ A) (i : Nat) :
    ∃ j u, j≤max 29 (A-31) ∧ u<m ∧ (u=1 ∨ u=6) ∧ Grid.col A (i+j)=6*u+3 := by
  have := sh.high
  have := Grid.col_lt i (by omega : 0<A)
  by_cases low : Grid.col A i < 9
  · refine ⟨Grid.col A i+A-39,6,by omega,by omega,.inr rfl,?_⟩
    exact see_col (by omega) (by omega) (by omega)
  by_cases mid : Grid.col A i < 39
  · refine ⟨Grid.col A i-9,1,by omega,by omega,.inl rfl,?_⟩
    exact see_col (by omega) (by omega) (by omega)
  refine ⟨Grid.col A i-39,6,by omega,by omega,.inr rfl,?_⟩
  exact see_col (by omega) (by omega) (by omega)

theorem mini_bound (G : MiniRegular m A h B P mask k D) (sh : Grid.Shape m A h)
    (gs : MiniGuards m A mask) (ha : 50 ≤ A) (hb : B=A*h)
    (i p s : Nat) (hp : 0<p) (sm : p<50*A*B)
    (lo : k*B ≤ i) (hi : i+p+s ≤ (k+D+1)*B)
    (e : ∀ j, j<s → regularWord P A h (i+j) = regularWord P A h (i+p+j)) :
    s ≤ p/A ∧ (p<B → s≤10) ∧ (p<4*B → s≤12) ∧ (p<5*B → s≤max 29 (A-31)) ∧ s<A := by
  have := sh.left
  have := sh.low
  have hA : 0 < A := by omega
  have hB : 0 < B := hb.symm ▸ Nat.mul_pos hA (by omega)
  by_cases little : s≤10
  · have hs : s ≤ p/A := by
      by_cases lt : p < 10*A
      · by_cases bad : p/A < s
        · exact False.elim (mini_small G sh hb i p hp lt lo (by omega) (fun j hj => e _ (by omega)))
        omega
      have ge := (Nat.le_div_iff_mul_le hA).mpr (Nat.le_of_not_lt lt)
      omega
    exact ⟨hs,by omega⟩
  obtain ⟨d,pe⟩ := mini_align G sh hb i p hp lo (by omega) (fun j hj => e _ (by omega))
  have dp : 0 < d := by
    by_cases dz : d=0
    · rw [dz,Nat.mul_zero] at pe;omega
    omega
  have dh : d < 50*A := by
    rw [pe,Nat.mul_comm B d] at sm
    exact (Nat.mul_lt_mul_right hB).mp sm
  have ge := Nat.le_mul_of_pos_right B dp
  have maxlen : s < A := by
    apply Nat.lt_of_not_le
    intro le
    obtain ⟨u,hu,move⟩ := gs.guard d dp dh
    obtain ⟨a,as',col⟩ := within_row i (6*u+3) (A:=A) (by omega)
    exact mini_fail G sh hb i p s lo hi e u d hu pe a (by omega) col
      (fun z _ low high => G.move sh low high hu (move z))
  have first : p < 4*B → s ≤ 12 := by
    intro lt
    have dl : d < 4 := (Nat.mul_lt_mul_right hB).mp (by rw [Nat.mul_comm d B,←pe];exact lt)
    apply Nat.le_of_not_lt
    intro hit
    obtain ⟨a,u,au,hu,col,on⟩ := first_hit sh gs hb i
    apply mini_fail G sh hb i p s lo hi e u d hu pe a (by omega) col
    intro b eq low high
    apply G.move sh low high hu
    subst b
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl <;>
      simp only [weight,Nat.add_zero,on,ite_true]
    all_goals repeat' first | omega | split
  have second : p < 5*B → s ≤ max 29 (A-31) := by
    intro lt
    by_cases before : p < 4*B
    · have := first before;omega
    have dl : d < 5 := (Nat.mul_lt_mul_right hB).mp (by rw [Nat.mul_comm d B,←pe];exact lt)
    have dg : 4 ≤ d := (Nat.mul_le_mul_right_iff hB).mp (by rw [Nat.mul_comm d B,←pe];omega)
    have dist : p=B*4 := by rw [pe,show d=4 by omega]
    apply Nat.le_of_not_lt
    intro hit
    obtain ⟨a,u,au,hu,which,col⟩ := fourth_hit sh ha i
    exact mini_fail G sh hb i p s lo hi e u 4 hu dist a (by omega) col
      (fun z _ low high => G.move sh low high hu (gs.four z u which))
  refine ⟨?_,by omega,first,second,maxlen⟩
  by_cases short : p < 4*B
  · have := first short
    have h : h ≤ p/A := (Nat.le_div_iff_mul_le hA).mpr (by rw [Nat.mul_comm h,←hb];omega)
    omega
  · have h : 4*h ≤ p/A := (Nat.le_div_iff_mul_le hA).mpr (by
      rw [Nat.mul_assoc,Nat.mul_comm h,←hb];omega)
    omega

end IGrid
