module
public import P.M89508
public import P.M06289

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w439130.w056416 TopologicalSpace

abbrev w594081 (g : ℕ) := Option (w574215 g)

def w144437 (x : w594081 g → ℂ) : Matrix (Fin g) (Fin g) ℂ := w708874 fun p => x (some p)

def w144373 (g : ℕ) : Opens (w594081 g → ℂ) :=
  ⟨{x | w137641 (w144437 x)},
    w779041.preimage (f := fun (x : w594081 g → ℂ) p => x (some p)) (by fun_prop)⟩

abbrev w034115 (g : ℕ) := w999892 (w144373 g)

instance : IsDomain (w034115 g) := by
  refine w999892.v951006 (fun x hx y hy a b ha hb hab => w947913 hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := w208607 (g := g)
  exact ⟨fun o => o.elim 0 t, ht⟩

theorem w959643 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (κ : ℂ) :
    ∃ x : w144373 g, w144437 x.1 = τ ∧ x.1 none = κ := by
  obtain ⟨t, ht⟩ := w734990 hτ.1
  have hx : w137641 (w144437 fun o => o.elim κ t) := by
    change w137641 (w708874 t)
    rw [ht]
    exact hτ
  exact ⟨⟨fun o => o.elim κ t, hx⟩, ht, rfl⟩

theorem w498059 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) :
    ContDiffOn ℂ ∞ (fun x : w594081 g → ℂ => w970752 s M (w144437 x) 0 c) (w144373 g) := by
  have hf : ContDiff ℂ ∞ (fun x : w594081 g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : w594081 g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) (w144373 g)
      {x | w137641 (w708874 x.1)} := fun x hx => hx
  have h := (w395468 s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, w970752, w144437]

def w969531 (g : ℕ) : w034115 g := w999892.w338039 (fun x => x none) (by fun_prop)

def w616038 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) : w034115 g :=
  w999892.w338039 _ (w498059 s M c)

def w252331 (M : ℕ) (c : w935068 g M) : w034115 g := w969531 g * w616038 0 M c

def w652013 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → w935068 g M) : ℂ :=
  (Matrix.of fun i j => w970752 {j} M τ 0 (E i)).det

def w829896 (M : ℕ) (E : Fin g → w935068 g M) : w034115 g :=
  w969531 g ^ (g + 2) * (Matrix.of fun i j => w616038 {j} M (E i)).det

def w637918 (F : w594081 g → w034115 g) : w034115 g :=
  ((2 * Real.pi * I) ^ Fintype.card (w574215 g))⁻¹ • (w969531 g ^ (2 * g + 3) * w999892.v882934 F)

def w725268 (M : ℕ) (f : Frame g M) : w034115 g := w637918 fun s => w252331 M (f s)

def w912376 (d : ℕ) (F : w034115 g) : Prop :=
  ∃ f : Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ x : w144373 g, F.1 x = x.1 none ^ d * f (w144437 x.1)

private theorem w481183 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (w034115 g)) (x : w144373 g) :
    A.det.1 x = (A.map fun F => F.1 x).det :=
  RingHom.map_det (w999892.v080867 x).toRingHom A

private theorem w825767 (g : ℕ) : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem w120201 (x : w594081 g → ℂ) (t : ℂ) (p : w574215 g) :
    w144437 (x + t • Pi.single (some p) 1) = w144437 x + t • w629181 p := by
  simp only [w144437, w708874, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

theorem w025360 (M : ℕ) (c : w935068 g M) (x : w144373 g) :
    (w252331 M c).1 x = x.1 none * w667951 M (w144437 x.1) c := by
  rw [w667951, w639509]
  rfl

theorem w556697 (M : ℕ) (E : Fin g → w935068 g M) (x : w144373 g) :
    (w829896 M E).1 x = x.1 none ^ (g + 2) * w652013 M (w144437 x.1) E := by
  have w573381 : ∀ F : w034115 g, F.1 x = w999892.v080867 x F := fun _ => rfl
  rw [w573381, w829896, map_mul, map_pow, AlgHom.map_det]
  rfl

theorem w671088 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) :
    w999892.w459871 (w144373 g) (Pi.single none 1) (w616038 s M c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine w999892.w521372 _ _
    (F := fun y => w970752 s M (w144437 y) 0 c) (fun _ => rfl) x ?_
  have h : (fun t : ℂ => w970752 s M (w144437 (x.1 + t • Pi.single none 1)) 0 c) =
      fun _ => w970752 s M (w144437 x.1) 0 c := by
    funext t
    simp [w144437]
  exact h ▸ hasDerivAt_const _ _

theorem w360144 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) (p : w574215 g) :
    w999892.w459871 (w144373 g) (Pi.single (some p) 1) (w616038 s M c) =
      (2 * Real.pi * I : ℂ) • w616038 (p.1.1 ::ₘ p.1.2 ::ₘ s) M c := by
  refine Subtype.ext (funext fun x => ?_)
  refine w999892.w521372 _ _
    (F := fun y => w970752 s M (w144437 y) 0 c) (fun _ => rfl) x ?_
  have hx : w137641 (w144437 x.1) := x.2
  have h := w544974 s hx (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  simp only [w120201]
  exact h

theorem w257698 (t : w594081 g) :
    w999892.w459871 (w144373 g) (Pi.single t 1) (w969531 g) = if t = none then 1 else 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine w999892.w521372 _ _ (F := fun y => y none) (fun _ => rfl) x ?_
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single t 1 : w594081 g → ℂ) none)).const_add (x.1 none)
  rw [one_mul] at h
  show HasDerivAt (fun s : ℂ => x.1 none + id s * (Pi.single t 1 : w594081 g → ℂ) none) _ 0
  convert h using 1
  split_ifs with ht
  · subst ht
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_apply, ite_eq_right (Ne.symm ht)]
    rfl

private theorem w971016 (M : ℕ) (c : w935068 g M) (t : w594081 g) (x : w144373 g) :
    (w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M c)).1 x =
      (t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) *
        t.elim (w667951 M (w144437 x.1) c) fun p => w424508 M (w144437 x.1) c p := by
  have hx : w137641 (w144437 x.1) := x.2
  rw [w252331, Derivation.leibniz, w257698]
  cases t with
  | none =>
    rw [w671088, ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul, mul_one]
    show _ = 1 * w667951 M (w144437 x.1) c
    rw [one_mul, w667951, w639509]
    rfl
  | some p =>
    rw [w360144, ite_eq_right (Option.some_ne_none p), smul_zero, add_zero]
    show _ = x.1 none * (2 * Real.pi * I) * w424508 M (w144437 x.1) c p
    rw [w025538 M hx c p]
    show x.1 none * ((2 * Real.pi * I) * w970752 (p.1.1 ::ₘ p.1.2 ::ₘ 0) M (w144437 x.1) 0 c) = _
    exact (mul_assoc _ _ _).symm

theorem w629404 (M : ℕ) (f : Frame g M) (x : w144373 g) :
    (w725268 M f).1 x = x.1 none ^ w277345 g * w593078 M (w144437 x.1) f := by
  have w513829 : (w999892.v882934 fun s => w252331 M (f s)).1 x =
      (x.1 none * (2 * Real.pi * I)) ^ Fintype.card (w574215 g) * w593078 M (w144437 x.1) f := by
    rw [w999892.v882934, w481183]
    have hA : (Matrix.of fun s t : w594081 g =>
        w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M (f s))).map (fun F => F.1 x) =
        Matrix.of fun s t => (fun t : w594081 g => t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) t *
          (Matrix.of fun s t : w594081 g => t.elim (w667951 M (w144437 x.1) (f s))
            fun p => w424508 M (w144437 x.1) (f s) p) s t := by
      ext s t
      rw [Matrix.map_apply, Matrix.of_apply, w971016]
      rfl
    rw [hA, Matrix.det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ]
    rfl
  have w573381 : ∀ F : w034115 g, F.1 x = w999892.v080867 x F := fun _ => rfl
  have hκ : w999892.v080867 x (w969531 g) = x.1 none := rfl
  have hn : w277345 g = Fintype.card (w574215 g) + (2 * g + 3) := by
    rw [w825767, w277345]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (w574215 g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [w573381, w725268, w637918, map_smul, map_mul, map_pow, hκ, ← w573381, w513829, hn, smul_eq_mul, mul_pow,
    pow_add]
  field_simp
  ring

end w439130.w611278
