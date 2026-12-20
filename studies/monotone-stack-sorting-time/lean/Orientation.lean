import Stack

open List
namespace MonoStack

def neg (p : Word) : Word := p.map (· |> Neg.neg)

@[simp] theorem neg_cons (a : ℤ) (p : Word) : neg (a::p) = -a::neg p := rfl
@[simp] theorem neg_nil : neg [] = [] := rfl
@[simp] theorem neg_neg (p : Word) : neg (neg p) = p := by
  induction p <;> simp_all
@[simp] theorem neg_length (p : Word) : (neg p).length = p.length := length_map _
@[simp] theorem neg_append (p q : Word) : neg (p++q) = neg p ++ neg q := map_append
@[simp] theorem neg_reverse (p : Word) : neg p.reverse = (neg p).reverse := by simp [neg]

@[simp] theorem mem_neg {p : Word} {a : ℤ} : a ∈ neg p ↔ -a ∈ p := by
  induction p with
  | nil => simp
  | cons b p ih =>
    simp only [neg_cons,mem_cons,ih]
    have : (a = -b) ↔ (-a = b) := by omega
    rw [this]

@[simp] theorem nodup_neg {p : Word} : (neg p).Nodup ↔ p.Nodup := by
  induction p <;> simp_all

@[simp] theorem asc_neg {p : Word} : Asc (neg p) ↔ Desc p := by
  simp only [Asc,Desc,neg,pairwise_map]
  simp

@[simp] theorem desc_neg {p : Word} : Desc (neg p) ↔ Asc p := by
  simpa only [neg_neg] using (asc_neg (p := neg p)).symm

@[simp] theorem mono_neg {p : Word} : Mono (neg p) ↔ Mono p := by
  unfold Mono
  rw [asc_neg,desc_neg,or_comm]

@[simp] theorem small_neg {p : Word} {a : ℤ} : Small (-a) (neg p) ↔ Large a p := by
  simp [Small,Large,neg]

@[simp] theorem large_neg {p : Word} {a : ℤ} : Large (-a) (neg p) ↔ Small a p := by
  simpa using (small_neg (a := -a) (p := neg p)).symm

@[simp] theorem endpt_neg {p : Word} {a : ℤ} : Endpt (-a) (neg p) ↔ Endpt a p := by
  simp [Endpt,or_comm]

theorem lead_flip {p : Word} (h : Lead p) : Lead (neg p) := by
  obtain ⟨a,s,rfl,e⟩ := h
  exact ⟨-a,neg s,rfl,endpt_neg.mpr e⟩

theorem tail_flip {p : Word} (h : Tail p) : Tail (neg p) := by
  obtain ⟨a,s,rfl,e⟩ := h
  exact ⟨-a,neg s,by simp,endpt_neg.mpr e⟩

@[simp] theorem lead_neg {p : Word} : Lead (neg p) ↔ Lead p :=
  ⟨fun h => by simpa using lead_flip h,lead_flip⟩

@[simp] theorem tail_neg {p : Word} : Tail (neg p) ↔ Tail p :=
  ⟨fun h => by simpa using tail_flip h,tail_flip⟩

@[simp] theorem fits_neg {x : ℤ} {s : Word} : Fits (-x) (neg s) ↔ Fits x s := by
  match s with
  | [] | [_] => exact Iff.rfl
  | a::b::s => simp only [neg_cons,Fits]; omega

theorem trim_neg (x : ℤ) (s : Word) :
    trim (-x) (neg s) = (neg (trim x s).1,neg (trim x s).2) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have e := fits_neg (x:=x) (s:=a::s)
    rw [neg_cons] at e
    by_cases f : Fits x (a::s) <;> simp [trim,e,f,ih]

theorem scan_neg (s p : Word) : scan (neg s) (neg p) =
    (neg (scan s p).1,neg (scan s p).2) := by
  induction p generalizing s with
  | nil => rfl
  | cons x p ih =>
    simp only [neg_cons,scan,trim_neg]
    rw [← neg_cons,ih,neg_append]

theorem run_neg (s p : Word) : run (neg s) (neg p) = neg (run s p) := by
  simp only [run,scan_neg,neg_append]

@[simp] theorem t_neg (p : Word) : t (neg p) = neg (t p) := run_neg [] p

theorem small_cons {p : Word} {a b : ℤ} :
    Small a (b::p) ↔ a < b ∧ Small a p := by simp [Small]

theorem large_cons {p : Word} {a b : ℤ} :
    Large a (b::p) ↔ b < a ∧ Large a p := by simp [Large]

theorem small_append {p q : Word} {a : ℤ} :
    Small a (p++q) ↔ Small a p ∧ Small a q := by simp only [Small,mem_append]; grind

theorem large_append {p q : Word} {a : ℤ} :
    Large a (p++q) ↔ Large a p ∧ Large a q := by simp only [Large,mem_append]; grind

theorem mono_push {s : Word} {x : ℤ} (hs : Mono s) (hd : (x::s).Nodup)
    (hf : Fits x s) : Mono (x::s) := (admissible_iff hd).mp ((fits_iff hs hd).mp hf)

theorem mono_fits {s : Word} {x : ℤ} (h : Mono (x::s)) : Fits x s := by
  match s with
  | [] | [_] => trivial
  | a::b::s =>
    simp only [Mono,Asc,Desc,pairwise_cons,mem_cons,forall_eq_or_imp] at h
    rcases h with h|h
    · exact .inl ⟨h.1.1,h.2.1.1⟩
    · exact .inr ⟨h.2.1.1,h.1.1⟩

theorem mono_tail {s : Word} {x : ℤ} (h : Mono (x::s)) : Mono s :=
  h.imp (fun z => (pairwise_cons.mp z).2) (fun z => (pairwise_cons.mp z).2)

theorem mono_input {s p L : Word} (h : Mono (p.reverse ++ s)) :
    run s (p ++ L) = run (p.reverse ++ s) L := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    rw [reverse_cons,append_assoc,singleton_append] at h ⊢
    have h' : Mono (a::s) := h.imp (fun z => (pairwise_append.mp z).2.1)
      (fun z => (pairwise_append.mp z).2.1)
    rw [cons_append,push (mono_fits h'),ih h]

theorem prefix_mono {p L : Word} (h : Mono p) :
    t (p ++ L) = run p.reverse L := by
  simpa only [t,append_nil] using
    (mono_input (s:=[]) (p:=p) (L:=L) (by simpa using (mono_reverse p).mpr h))

theorem t_mono {p : Word} (h : Mono p) : t p = p.reverse := by
  simpa using prefix_mono (L:=[]) h

end MonoStack
