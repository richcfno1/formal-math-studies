import Progression

namespace Cycles

def atoms (xs : List AP) (q : ℕ) := xs.flatMap (fun x => x.values q)

def sep : List AP → Bool
  | [] => true
  | x :: xs => xs.all (x.apart ·) && sep xs

def total : List AP → A
  | [] => ⟨0,0⟩
  | x :: xs => x.n.add (total xs)

def ok (N : A) (xs : List AP) := xs.all (AP.safe N) && sep xs

def complete (N : A) (xs : List AP) :=
  ok N xs && decide ((total xs).a = N.a) && decide ((total xs).b = N.b)

theorem atoms_bounds {N : A} {xs : List AP} (h : ok N xs) (q : ℕ) :
    ∀ u ∈ atoms xs q, Vertex (N.val q) u := by
  intro u hu
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hu
  exact AP.within (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ‹ok N xs›).1 _ hx) h

theorem atoms_unique {N : A} {xs : List AP} (h : ok N xs) (q : ℕ) :
    (atoms xs q).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ok,List.all_cons,Bool.and_eq_true,sep] at h
    change (x.values q ++ atoms xs q).Nodup
    refine List.nodup_append.mpr ⟨AP.unique h.1.1 q,
      ih (Bool.and_eq_true_iff.mpr ⟨h.1.2,h.2.2⟩),?_⟩
    intro u hu v hv
    obtain ⟨y,hy,hey⟩ := List.mem_flatMap.mp hv
    exact AP.ne (List.all_eq_true.mp h.2.1 y hy) hu hey

theorem atoms_total {N : A} {xs : List AP} (h : ok N xs) (q : ℕ) :
    ((atoms xs q).length : ℤ) = (total xs).val q := by
  induction xs with
  | nil => simp [atoms,total,A.val]
  | cons x xs ih =>
    simp only [ok,List.all_cons,Bool.and_eq_true,sep] at h
    change ((x.values q ++ atoms xs q).length : ℤ) = _
    have r := h.1.1
    simp only [AP.safe,Bool.and_eq_true] at r
    have p := A.lt r.1.1.1 q
    simp only [A.val,zero_mul,zero_add] at p
    change 0 < x.n.val q at p
    have g := ih (Bool.and_eq_true_iff.mpr ⟨h.1.2,h.2.2⟩)
    simp only [List.length_append,AP.values,List.length_map,List.length_range,total,A.add_val]
    omega

theorem exact_cover {N : A} {xs : List AP} (h : complete N xs) (q : ℕ) :
    ((atoms xs q).length : ℤ) = N.val q ∧
    ∀ u, Vertex (N.val q) u → u ∈ atoms xs q := by
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq] at h
  have len := atoms_total h.1.1 q
  rw [A.val, h.1.2, h.2] at len
  exact ⟨len,permutes (atoms_unique h.1.1 q) len (atoms_bounds h.1.1 q)⟩

end Cycles
