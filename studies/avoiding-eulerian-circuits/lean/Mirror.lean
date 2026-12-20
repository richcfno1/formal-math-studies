import Minimum
import Schedule

namespace Avoid
variable {V E : Type} {G : Graph V E} {m : ℕ} {v : V} {f g : ℕ → V}

def rev (m : ℕ) (f : ℕ → V) (t : ℕ) := f (m-t)

theorem Circuit.reverse (h : Circuit G m v f) : Circuit G m v (rev m f) := by
  refine ⟨h.last,by simpa [rev] using h.first,?_,?_⟩
  · intro t ht
    have p := turn (h.step (m-(t+1)) (by omega))
    rwa [show m-(t+1)+1=m-t by omega] at p
  · intro e
    have iff (t : ℕ) (ht : t < m) : Uses G (rev m f) e t ↔ Uses G f e (m-(t+1)) := by
      unfold Uses rev
      rw [show m-(t+1)+1=m-t by omega]
      exact ⟨fun a => same_link (Or.inr rfl) a,fun a => same_link (Or.inr rfl) a⟩
    obtain ⟨t,⟨ht,he⟩,hu⟩ := h.once e
    refine ⟨m-(t+1),⟨by omega,(iff _ (by omega)).mpr ?_⟩,?_⟩
    · rwa [show m-(m-(t+1)+1)=t by omega]
    rintro k ⟨hk,hk'⟩
    have := hu _ ⟨by omega,(iff k hk).mp hk'⟩
    omega

theorem Apart.reverse (h : Apart G m f g) : Apart G m (rev m f) (rev m g) := by
  intro t ht hu
  exact h _ (by omega) (by omega)

theorem midpoint (hf : Circuit G m v f) (av : Apart G m f g) (hm : 2 ≤ m) :
    f (m/2) ≠ rev m g (m/2) := by
  intro eq
  unfold rev at eq
  have t := av (m/2) (by omega) (by omega)
  rcases show m-m/2=m/2 ∨ m-m/2=m/2+1 by omega with e|e
  · rw [e] at eq
    exact t.1 eq
  · rw [e] at eq
    have adj := hf.step (m/2) (by omega)
    rw [eq] at adj
    exact (av (m/2+1) (by omega) (by omega)).2 (turn adj)

theorem delay (hg : Circuit G m v g)
    (av : Apart G m f g) {i j : ℕ} (hi : 0 < i) (hu : i < m) (eq : f i = g j) :
    i+2 ≤ j ∨ j+2 ≤ i := by
  obtain ⟨ne,na⟩ := av i hi hu
  by_contra! bad
  rcases show j=i ∨ j=i+1 ∨ i=j+1 by omega with rfl|rfl|rfl
  · exact ne eq
  · rw [eq] at na
    exact na (turn (hg.step _ hu))
  · rw [eq] at na
    exact na (hg.step _ (by omega))

namespace Lengths
variable {C : Lengths} {d a b c : I}

theorem frame_of (hd : d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    C.Frame d a b c := by
  have trivial : ∀ i j k p : I, i ≠ j → i ≠ k → i ≠ p → j ≠ k → j ≠ p → k ≠ p →
      ∀ t, t=i ∨ t=j ∨ t=k ∨ t=p := by decide
  obtain ⟨da,db,dc,ab,ac,bc⟩ := hd
  have full := trivial d a b c da db dc ab ac bc
  refine ⟨⟨da,db,dc,ab,ac,bc⟩,full,?_⟩
  let s : I → I := ![a,b,c,d]
  have sur : Function.Surjective s := by
    intro i
    rcases full i with rfl|rfl|rfl|rfl
    · exact ⟨3,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  let e := Equiv.ofBijective s ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,rfl⟩)
  have eq := Fintype.sum_equiv e (fun i => C.l (s i)) C.l (by intro; rfl)
  rw [Fin.sum_univ_four,Fin.sum_univ_four] at eq
  exact eq.symm

theorem fill (C : Lengths) {d a : I} (hd : d ≠ a) : ∃ b c, C.Frame d a b c := by
  have choose : ∀ d a : I, d ≠ a → ∃ b c, d ≠ b ∧ d ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide
  obtain ⟨b,c,h⟩ := choose d a hd
  exact ⟨b,c,frame_of ⟨hd,h⟩⟩

theorem room (C : Lengths) (d : I) : C.l d+6 ≤ C.size := by
  have h : ∀ d : I, ∃ a, d ≠ a := by decide
  obtain ⟨a,ha⟩ := h d
  obtain ⟨b,c,F⟩ := C.fill ha
  have e := F.total
  have u := C.ok a
  have v := C.ok b
  have w := C.ok c
  omega

theorem room_two (C : Lengths) {d a : I} (h : d ≠ a) : C.l d+C.l a+4 ≤ C.size := by
  obtain ⟨b,c,F⟩ := C.fill h
  have e := F.total
  have v := C.ok b
  have w := C.ok c
  omega

end Lengths
end Avoid
