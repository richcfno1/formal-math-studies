import Intermediate.IGridMiniSeamWindow
import Intermediate.IGridMiniCross

namespace IGrid

variable {α : Type} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
variable {m A h B k D E : Nat} {W : Nat → α}

private theorem miniCombine (sh : Grid.Shape m A h) (ha : 50≤A) (hb : B=A*h)
    (p s t : Nat) (big : 42*A≤p) (more : A<128 → 46*A≤p)
    (left : (p<B → s≤10) ∧ (p<4*B → s≤12) ∧ (p<5*B → s≤max 29 (A-31)) ∧ s<A)
    (cross : (p<B → t≤26) ∧ (p<3*B → t≤28) ∧ t≤A+(A-6*m)+5) :
    s+t+6 ≤ p/A := by
  have := sh.left
  have := sh.high
  have ap : 0<A := by omega
  have lower (d : Nat) (l : d*B≤p) : d*h ≤ p/A := by
    apply (Nat.le_div_iff_mul_le ap).mpr
    rwa [Nat.mul_assoc,Nat.mul_comm h A,←hb]
  by_cases lt : p<B
  · have := (Nat.le_div_iff_mul_le ap).mpr big
    omega
  by_cases l3 : p<3*B
  · by_cases small : A < 128
    · have := (Nat.le_div_iff_mul_le ap).mpr (more small)
      omega
    · have := lower 1 (by omega)
      omega
  by_cases l4 : p<4*B
  · have := lower 3 (by omega)
    omega
  by_cases l5 : p<5*B
  · have := lower 4 (by omega)
    omega
  have := lower 5 (by omega)
  omega

private theorem miniSplitWindow (i p b c t : Nat) (bc : b≤c ∧ c≤b+6)
    (hi : i≤c) (ht : i+t≤i+p) :
    ∃ l r a z,
      t ≤ max l r + z + 6 ∧
      (l ≠ 0 → l≤t ∧ i+p+l≤b) ∧
      (r ≠ 0 → i+(c-i)=c ∧ c+p+r=i+p+t ∧ c-i+r=t) ∧
      (z ≠ 0 → a+z≤t ∧ i+a+z≤b ∧ c≤i+p+a) := by
  refine ⟨min t (b-(i+p)),t-(c-i),c-(i+p),min t (b-i)-(c-(i+p)),?_,?_,?_,?_⟩
  · by_cases w : b≤i+p
    · by_cases v : i+t≤b <;> omega
    · omega
  · intro e
    have := Nat.min_le_left t (b-(i+p))
    have := Nat.min_le_right t (b-(i+p))
    omega
  · omega
  · intro e
    have := Nat.min_le_left t (b-i)
    have := Nat.min_le_right t (b-i)
    omega

set_option maxHeartbeats 600000 in
theorem mini_seam_bound
    (G : MiniRegular m A h B P mask k D) (H : MiniRegular m A h B P mask (k+D+1) E)
    (sh : Grid.Shape m A h) (gs : MiniGuards m A mask) (ha : 50≤A) (hb : B=A*h)
    (full : ∀ u, mask (k+D) u=true)
    (hd : 1≤D) (he : 1≤E)
    (prev : ∀ u,u<m → mask (k+D-1) u = decide (u≠6 ∧ (u≠8 ∨ A<64)))
    (next : ∀ u,u<m → mask (k+D+1) u=true)
    (bridge : ∀ x, x≤A → P (k+D+1) x = P (k+D) (spin m (seamPerm m A x)))
    (old : ∀ x, k*B≤x → x<(k+D+1)*B → W x=regularWord P A h x)
    (mid : ∀ x, x<A → W ((k+D+1)*B+x)=P (k+D) (spin m (A-1-x)))
    (new : ∀ x, (k+D+1)*B+seamLen m A ≤ x → x<(k+D+1+E+1)*B →
      W (x+1)=regularWord P A h x)
    (i p : Nat) (hp : 0<p) (sm : p<50*A*B)
    (lo : k*B≤i) (hi : i+p+(p/A+1) ≤ (k+D+1+E+1)*B+1)
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False := by
  by_cases left : i+p+(p/A+1) ≤ (k+D+1)*B+A
  · exact MiniWindow.left_only G sh gs ha hb full old mid i p hp sm lo left eq
  by_cases right : (k+D+1)*B+seamLen m A+1 ≤ i
  · exact MiniWindow.right_only H sh gs ha hb new i p hp sm right hi eq
  by_cases tiny : p<42*A ∨ (A<128 ∧ p<46*A)
  · exact MiniWindow.short_cross G H sh ha hb hd he prev next bridge old mid new i p hp tiny lo (by omega)
      (by omega) eq
  have big : 42*A≤p := Nat.le_of_not_lt (fun e => tiny (.inl e))
  have more : A<128 → 46*A≤p := fun a => Nat.le_of_not_lt (fun e => tiny (.inr ⟨a,e⟩))
  clear tiny
  have bound : p/A+1+6≤p := by
    have m1 := Nat.div_mul_le_self p A
    have m2 := Nat.mul_le_mul_left (p/A) (show 2≤A by omega)
    omega
  let b := (k+D+1)*B
  let c := b+seamLen m A+1
  let t := p/A+1
  have sl := seamLen_le m A
  have cf : b≤c ∧ c≤b+6 := by unfold c; omega
  have hx : i+t≤i+p := by unfold t;omega
  obtain ⟨l,r,a,z,fit,hl,hr,hz⟩ := miniSplitWindow i p b c t cf
    (by unfold c b;omega) hx
  let good := fun s : Nat =>
    (p<B → s≤10) ∧ (p<4*B → s≤12) ∧ (p<5*B → s≤max 29 (A-31)) ∧ s<A
  have lg : good l := by
    by_cases e : l=0
    · unfold good; omega
    have lt := hl e
    apply (mini_bound G sh gs ha hb i p l hp sm lo lt.2 ?_).2
    intro j hj
    rw [← old _ (by omega) (by change i+j<b;omega),
        ← old _ (by omega) (by change i+p+j<b;omega)]
    exact eq j (by change j<t;omega)
  clear hl
  have rg : good r := by
    by_cases e : r=0
    · unfold good; omega
    have facts := hr e
    have low : (k+D+1)*B+seamLen m A=c-1 := by unfold c b;omega
    apply (mini_bound H sh gs ha hb (c-1) p r hp sm (by omega)
      (by change i+p+t≤_ at hi;omega) ?_).2
    intro j hj
    change i+p+t≤_ at hi
    rw [← new _ (by omega) (by omega),← new _ (by omega) (by omega),
      show c-1+j+1=i+(c-i+j) by omega,show c-1+p+j+1=i+p+(c-i+j) by omega]
    exact eq _ (by change _<t;omega)
  clear hr
  have zc : (p<B → z≤26) ∧ (p<3*B → z≤28) ∧ z≤A+(A-6*m)+5 := by
    by_cases e : z=0
    · omega
    have facts := hz e
    have low : (k+D+1)*B+seamLen m A=c-1 := by unfold c b;omega
    change i+p+t≤_ at hi
    apply MiniCrossing.bound G H sh bridge hb ha (i+a) (i+p+a-1) p z
      (by omega) (by omega) facts.2.1 (by omega) (by omega)
    intro j hj
    rw [← old _ (by omega) (by change i+a+j<b;omega),← new _ (by omega) (by omega),
      Nat.add_assoc i a j,show i+p+a-1+j+1=i+p+(a+j) by omega]
    exact eq _ (by change _<t;omega)
  have both : good (max l r) := by
    rcases Nat.le_total l r with h|h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]
  have bad := miniCombine sh ha hb p _ _ big more both zc
  clear zc lg rg both hz
  unfold t at fit
  omega

end IGrid
