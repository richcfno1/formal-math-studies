import Moments
import Mathlib.Data.Finset.Max

namespace RayMask

abbrev Mask := Finset Point
def On (S : Mask) (F : Grid) := ∀ n y, F n y ≠ 0 → (n,y) ∈ S
def Within (S : Mask) (N : ℕ) := ∀ p ∈ S, p.1 ≤ N
def next (d : Channel) (p : Point) : Point := (p.1+1,p.2+d.1)
def ray (d : Channel) (r : ℤ) (n : ℕ) : Point := (n,r+n*d.1)
def Solid (S : Mask) (d : Channel) :=
  ∀ r a b, ray d r a ∈ S → ray d r b ∈ S →
    ∀ n, a ≤ n → n ≤ b → ray d r n ∈ S
def ConvexFor (S : Mask) (l : List Channel) := ∀ d ∈ l, Solid S d
def cut (S : Mask) (d : Channel) := S.filter fun p => next d p ∈ S
def core (S : Mask) : List Channel → Mask
  | [] => S
  | d::l => core (cut S d) l

variable {S : Mask} {N : ℕ} {F : Grid} {d e : Channel} {l : List Channel}

theorem bounded_on (h : On S F) : RightBounded F := by
  intro n
  by_cases hs : S.Nonempty
  · refine ⟨(S.image Prod.snd).sup' ?_ id,?_⟩
    · exact hs.image _
    · intro y hy
      have hm : y ∈ S.image Prod.snd := Finset.mem_image.mpr ⟨(n,y),h _ _ hy,rfl⟩
      exact Finset.le_sup' id hm
  · exact ⟨0,fun y hy => (hs ⟨_,h _ y hy⟩).elim⟩

theorem ends_on (h : On S F) (ht : Within S N) : Ends N F := by
  intro n hn y
  by_contra hx
  exact (Nat.not_le.mpr hn) (ht (n,y) (h n y hx))

theorem mem_cut (p : Point) : p ∈ cut S d ↔ p ∈ S ∧ next d p ∈ S :=
  Finset.mem_filter

theorem core_sub (S : Mask) (l : List Channel) : core S l ⊆ S := by
  induction l generalizing S with
  | nil => exact Finset.Subset.refl _
  | cons d l ih => exact (ih (cut S d)).trans (Finset.filter_subset _ _)

theorem next_ray (d e : Channel) (r : ℤ) (n : ℕ) :
    next d (ray e r n) = ray e (r+d.1-e.1) (n+1) := by
  simp only [next,ray,Nat.cast_succ]
  congr 1
  ring

theorem solid_cut (h : Solid S e) (d : Channel) : Solid (cut S d) e := by
  intro r a b ha hb n hn hm
  rw [mem_cut,next_ray] at ha hb ⊢
  exact ⟨h r a b ha.1 hb.1 n hn hm,
    h _ _ _ ha.2 hb.2 _ (Nat.succ_le_succ hn) (Nat.succ_le_succ hm)⟩

theorem diff_on (h : On (cut S d) F) : On S (diff d F) := by
  intro n y hy
  cases n with
  | zero => exact (mem_cut _ |>.mp (h 0 y hy)).1
  | succ n =>
    by_cases hx : F (n+1) y = 0
    · have hp : F n (y-d.1) ≠ 0 := by
        intro h'
        simp [diff,hx,h'] at hy
      simpa [next] using ((mem_cut _).mp (h _ _ hp)).2
    · exact ((mem_cut _).mp (h _ _ hx)).1

theorem weave_on (h : On (core S l) F) : On S (weave l F) := by
  induction l generalizing S with
  | nil => exact h
  | cons d l ih => exact diff_on (ih h)

theorem earlier (h : On S (diff d F)) (r : ℤ) (n : ℕ) (hn : F n (r+n*d.1) ≠ 0) :
    ∃ a ≤ n, ray d r a ∈ S := by
  induction n with
  | zero => exact ⟨0,le_rfl,h _ _ hn⟩
  | succ n ih =>
    by_cases ht : F n (r+n*d.1) = 0
    · refine ⟨n+1,le_rfl,h _ _ ?_⟩
      rw [diff,show r+↑(n+1)*d.1-d.1=r+↑n*d.1 by push_cast; ring,ht,mul_zero,sub_zero]
      exact hn
    · obtain ⟨a,ha,he⟩ := ih ht
      exact ⟨a,by omega,he⟩

theorem later (h : On S (diff d F)) (hd : d.2 ≠ 0) (ht : Ends N F) (r : ℤ)
    (n : ℕ) (hn : F n (r+n*d.1) ≠ 0) : ∃ b > n, ray d r b ∈ S := by
  suffices aux : ∀ j a : ℕ, N < a+j → F a (r+a*d.1) ≠ 0 → ∃ b > a, ray d r b ∈ S from
    aux (N+1) n (by omega) hn
  intro j
  induction j with
  | zero =>
    intro a ha hv
    exact (hv (ht _ ha _)).elim
  | succ j ih =>
    intro a ha hv
    by_cases hz : F (a+1) (r+↑(a+1)*d.1) = 0
    · refine ⟨a+1,by omega,h _ _ ?_⟩
      rw [diff,hz,show r+↑(a+1)*d.1-d.1=r+↑a*d.1 by push_cast; ring,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hd hv)
    · obtain ⟨b,hb,hx⟩ := ih (a+1) (by omega) hz
      exact ⟨b,by omega,hx⟩

theorem shrink (h : On S (diff d F)) (hd : d.2 ≠ 0) (ht : Ends N F)
    (hs : Solid S d) : On (cut S d) F := by
  intro n y hy
  let r := y-n*d.1
  have he : r+n*d.1 = y := sub_add_cancel _ _
  have hn : F n (r+n*d.1) ≠ 0 := he.symm ▸ hy
  obtain ⟨a,ha,h₁⟩ := earlier h r n hn
  obtain ⟨b,hb,h₂⟩ := later h hd ht r n hn
  rw [mem_cut]
  constructor
  · simpa only [ray,he] using hs r _ _ h₁ h₂ _ ha hb.le
  · have hv := hs r _ _ h₁ h₂ (n+1) (by omega) hb
    rw [ray,show r+↑(n+1)*d.1 = y+d.1 by push_cast; rw [add_mul,one_mul,← add_assoc,he]] at hv
    exact hv

theorem shrink_all (h : On S (weave l F)) (hl : Active l) (ht : Ends N F)
    (hs : ConvexFor S l) : On (core S l) F := by
  induction l generalizing S with
  | nil => exact h
  | cons d l ih =>
    have hx := shrink h (parts hl).1 (extend_end ht l) (hs d List.mem_cons_self)
    exact ih hx (parts hl).2 (fun e he => solid_cut (hs e (List.mem_cons_of_mem _ he)) d)

end RayMask
