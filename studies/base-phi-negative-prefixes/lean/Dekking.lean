import Arms

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


variable {w : List Bool} {N : ℤ} {k : ℕ} {s : ℕ→ℤ} {f : ℕ→Bool}

theorem central_criterion (h : Legal w) (hne : w≠[]) :
    N∈Occ w ↔ ∃ n, Around (startsLow w) (central w n) N := by
  rw [location h hne,central]
  split
  next hp =>
    constructor
    · rintro (⟨_,ha⟩|⟨n,ha⟩)
      · exact ⟨0,ha⟩
      exact ⟨n+1,ha⟩
    rintro ⟨n,ha⟩
    cases n with
    | zero => exact Or.inl ⟨hp,ha⟩
    | succ n => exact Or.inr ⟨n,ha⟩
  next hp => simp [hp]

theorem single (h : Legal w) (hne : w≠[]) (hi : ¬startsLow w) :
    Occ w=arm (central w) (-1) := by
  ext n
  rw [central_criterion h hne]
  simp [Around,hi,arm,sub_eq_add_neg]

theorem triple (h : Legal w) (hne : w≠[]) (hi : startsLow w) :
    Occ w=arm (central w) (-1) ∪ arm (central w) 0 ∪ arm (central w) 1 := by
  ext n
  rw [central_criterion h hne]
  simp [Around,hi,arm,sub_eq_add_neg,exists_or,or_assoc]

/-- A strictly increasing enumeration in one of the three named families. -/
def V (a b : ℤ) (U : Set ℤ) := ∃ s : ℕ→ℤ, StrictMono s ∧ Family a b s ∧ U=Set.range s

def trident (a b : ℤ) (O : Set ℤ) := ∃ U V' W,
  V a b U ∧ V a b V' ∧ V a b W ∧ Disjoint U V' ∧ Disjoint U W ∧ Disjoint V' W ∧ O=U∪V'∪W

/-- The alternative in the conjecture. All arms use the same two Lucas numbers. -/
def conjecture (O : Set ℤ) := ∃ i j : ℕ, V (lucas i) (lucas j) O ∨ trident (lucas i) (lucas j) O

theorem arm_V (hd : Diffs (lucas (k+3)) (lucas (k+2)) f s)
    (hf : f=F ∨ f=G ∨ f=H) (r : ℤ) :
    V (lucas (k+3)) (lucas (k+2)) (arm s r) := by
  have h' : Diffs (lucas (k+3)) (lucas (k+2)) f (fun i => s i+r) := by
    intro n;have := hd n;dsimp;omega
  refine ⟨_,h'.increasing,?_,?_⟩
  · unfold Family
    rcases hf with rfl|rfl|rfl <;> tauto
  ext n
  simp [arm,Set.mem_range,eq_comm]

theorem gaps_family (w : List Bool) : gaps w=F ∨ gaps w=G ∨ gaps w=H := by
  unfold gaps;split_ifs <;> simp

theorem classification (h : Legal w) (hne : w≠[]) (hk : width w=k+1) :
    V (lucas (k+3)) (lucas (k+2)) (Occ w) ∨ trident (lucas (k+3)) (lucas (k+2)) (Occ w) := by
  have hd := central_diff hk
  have hv := arm_V hd (gaps_family w)
  by_cases hi : startsLow w
  · right
    exact ⟨_,_,_,hv (-1),hv 0,hv 1,hd.disjoint (by decide) (by decide),
      hd.disjoint (by decide) (by decide),hd.disjoint (by decide) (by decide),triple h hne hi⟩
  left
  rw [single h hne hi]
  exact hv _

theorem dekking (h : Legal w) (hne : w≠[]) : conjecture (Occ w) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (width_pos hne).ne'
  exact ⟨_,_,classification h hne hk⟩

def PosOcc (w : List Bool) : Set ℤ := {N | 1≤N ∧ ∃ x, Expansion N x ∧ Starts x w}

theorem positive_domain :
    N∈PosOcc w ↔ (N=1 ∧ Starts 0 w) ∨ N∈Occ w := by
  constructor
  · rintro ⟨hn,x,hE,hs⟩
    rcases hn.eq_or_lt with rfl|hn
    · rw [unit_only.mp hE] at hs
      exact Or.inl ⟨rfl,hs⟩
    exact Or.inr ⟨hn,x,hE,hs⟩
  rintro (⟨rfl,hs⟩|⟨hn,h⟩)
  · exact ⟨le_rfl,0,unit_only.mpr rfl,hs⟩
  exact ⟨by omega,h⟩

theorem positive_dekking (h : Legal w) (hne : w≠[]) : conjecture (PosOcc w) := by
  by_cases hz : Starts 0 w
  case neg =>
    have he : PosOcc w=Occ w := by ext n;rw [positive_domain];simp [hz]
    rw [he]
    exact dekking h hne
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (width_pos hne).ne'
  obtain ⟨hs,hl⟩ := empty_tail hz
  have hi := (starts_low_iff hne hz).mp tau_pos
  have hb : base w=0 := by simp [base,tr,hs,hl]
  have hc : central w=core w := by simp [central,hs]
  have hd := core_diff hk
  have hv := arm_V hd (Or.inl rfl)
  have h3 : core w 0=0+(if Even (k+1) then lucas (k+3) else lucas (k+2)) := by
    rw [core_zero hk,hb]
  have hp := hd.pre h3
  have hf : (if Even (k+1) then H else G)=F ∨ (if Even (k+1) then H else G)=G ∨
      (if Even (k+1) then H else G)=H := by split <;> simp
  refine ⟨_,_,Or.inr ⟨_,_,_,hv (-1),hv 0,arm_V hp hf 1,
    hd.disjoint (by decide) (by decide),?_,?_,?_⟩⟩
  · rw [arm_pre,Set.disjoint_left]
    rintro N ⟨i,rfl⟩ (he|hh)
    · have := hd.increasing.monotone (Nat.zero_le i)
      have := hp.step_bound 0 1 (by decide)
      change 0+3≤core w 0 at this
      omega
    exact Set.disjoint_left.mp (hd.disjoint (r:=-1) (t:=1) (by decide) (by decide)) ⟨i,rfl⟩ hh
  · rw [arm_pre,Set.disjoint_left]
    rintro N ⟨i,rfl⟩ (he|hh)
    · have := hd.increasing.monotone (Nat.zero_le i)
      have := hp.step_bound 0 1 (by decide)
      change 0+3≤core w 0 at this
      omega
    exact Set.disjoint_left.mp (hd.disjoint (r:=0) (t:=1) (by decide) (by decide)) ⟨i,rfl⟩ hh
  rw [arm_pre]
  ext n
  rw [positive_domain,triple h hne hi,hc]
  simp [hz]

theorem V_nonempty {a b : ℤ} {U : Set ℤ} (h : V a b U) : U.Nonempty := by
  obtain ⟨s,_,_,rfl⟩ := h
  exact ⟨s 0,0,rfl⟩

theorem occ_legal (h : (Occ w).Nonempty) : Legal w := by
  obtain ⟨N,_,x,he,hs⟩ := h
  exact legal_of_starts he.info.1 he.info.2.1 hs

theorem scope (hne : w≠[]) : conjecture (Occ w) ↔ Legal w := by
  refine ⟨?_,fun h => dekking h hne⟩
  rintro ⟨i,j,h|⟨U,V',W,h,_,_,_,_,_,he⟩⟩
  · exact occ_legal (V_nonempty h)
  obtain ⟨n,hn⟩ := V_nonempty h
  exact occ_legal ⟨n,by rw [he];exact Or.inl (Or.inl hn)⟩

theorem empty_word : conjecture (Occ []) := by
  let s (n : ℕ) := (n:ℤ)+2
  refine ⟨1,1,Or.inl ⟨s,?_,Or.inl ?_,?_⟩⟩
  · intro i j h
    dsimp [s]
    omega
  · intro n
    simp [s,lucas]
  ext n
  constructor
  · rintro ⟨hn,_⟩
    exact ⟨(n-2).toNat,by dsimp [s];omega⟩
  rintro ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := expansion_exists (s i) (by dsimp [s];omega)
  exact ⟨by dsimp [s];omega,x,hx,trivial⟩

end Phi
