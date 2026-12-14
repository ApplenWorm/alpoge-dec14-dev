module
public import P.M83181
public import P.M26443

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField w351061 Polynomial
open scoped Polynomial.Bivariate

section Point
variable {F : Type} [Field F] [NumberField F] {J : ℝ}

def w836093 (J : ℝ) (x : F) : ℕ := ⌈ht x / max 1 J⌉₊

omit [NumberField F] in
private theorem w749675 (J : ℝ) : (0 : ℝ) < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)

omit [NumberField F] in
private theorem w857184 (J : ℝ) : Real.log 2 ≤ max 1 J := by
  have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  linarith [le_max_left 1 J]

theorem w762587 {x : F} {n : ℕ} : w836093 J x ≤ n ↔ ht x ≤ n * max 1 J := by
  rw [w836093, Nat.ceil_le, div_le_iff₀ (w749675 J)]

theorem w428113 (x y : F) : w836093 J (x * y) ≤ w836093 J x + w836093 J y := by
  rw [w762587]
  have hx := (w762587 (J := J) (x := x)).mp le_rfl
  have hy := (w762587 (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [w748277 x y]

theorem w994795 (x y : F) : w836093 J (x + y) ≤ w836093 J x + w836093 J y + 1 := by
  rw [w762587]
  have hx := (w762587 (J := J) (x := x)).mp le_rfl
  have hy := (w762587 (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [w080101 x y, w857184 J]

variable (F J) in
def w438057 : v100803 F where
  size := w836093 J
  size_zero := by simp [w836093]
  size_one := by simp [w836093]
  w745277 x := by simp [w836093]
  w838423 := w428113
  w704199 := w994795

theorem w165395 {x : F} {n : ℕ} : (w438057 F J).size x ≤ n ↔ ht x ≤ n * max 1 J := w762587

@[simp] theorem w190876 (x : F) : (w438057 F J).size x⁻¹ = (w438057 F J).size x := by
  simp only [w438057, w836093, w212495]

theorem w119515 (x y : F) :
    (w438057 F J).size (x / y) ≤ (w438057 F J).size x + (w438057 F J).size y := by
  rw [div_eq_mul_inv]
  exact ((w438057 F J).w838423 x y⁻¹).trans (by rw [w190876])

theorem w117088 (j : ℕ) : (w438057 F J).size (algebraMap ℚ F (j : ℚ)⁻¹) ≤ j := by
  rw [map_inv₀, map_natCast, w190876]
  exact (w438057 F J).w174568 j

theorem w122874 {N n : ℕ} (h : Real.log N ≤ n * max 1 J) : (w438057 F J).size (N : F) ≤ n := by
  rw [w165395]
  exact (w229109 N).trans h

end Point

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

def w887313 (x : w314732 F H) : ℕ := sInf {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}

private theorem w214810 {x : w314732 F H} {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ o, ht (x.1 o) ≤ m * max 1 (H o)) : ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := fun o =>
  (hm o).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (w749675 (H o)).le)

private theorem w987752 (x : w314732 F H) :
    {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}.Nonempty := by
  obtain ⟨C, hC⟩ := w314732.v674953.mp x.2
  exact ⟨⌈C⌉₊, fun o => (hC o).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (w749675 (H o)).le)⟩

theorem w153012 {x : w314732 F H} {n : ℕ} :
    w887313 x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) :=
  ⟨fun h => w214810 h (Nat.sInf_mem (w987752 x)), fun h => Nat.sInf_le h⟩

theorem w367855 : w887313 (0 : w314732 F H) = 0 :=
  Nat.le_zero.mp (w153012.mpr fun o => by simp)

theorem w643493 : w887313 (1 : w314732 F H) = 0 :=
  Nat.le_zero.mp (w153012.mpr fun o => by simp)

theorem w037764 (x : w314732 F H) : w887313 (-x) = w887313 x := by
  refine le_antisymm (w153012.mpr fun o => ?_) (w153012.mpr fun o => ?_)
  · simpa using w153012.mp (le_refl (w887313 x)) o
  · simpa using w153012.mp (le_refl (w887313 (-x))) o

theorem w629846 (x y : w314732 F H) : w887313 (x * y) ≤ w887313 x + w887313 y := by
  refine w153012.mpr fun o => ?_
  have hx := w153012.mp (le_refl (w887313 x)) o
  have hy := w153012.mp (le_refl (w887313 y)) o
  have h := w748277 (x.1 o) (y.1 o)
  show ht (x.1 o * y.1 o) ≤ ((w887313 x + w887313 y : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

theorem w138349 (x y : w314732 F H) : w887313 (x + y) ≤ w887313 x + w887313 y + 1 := by
  refine w153012.mpr fun o => ?_
  have hx := w153012.mp (le_refl (w887313 x)) o
  have hy := w153012.mp (le_refl (w887313 y)) o
  have h := w080101 (x.1 o) (y.1 o)
  have h2 := w857184 (H o)
  show ht (x.1 o + y.1 o) ≤ ((w887313 x + w887313 y + 1 : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

variable (F H) in
def w943866 : v100803 (w314732 F H) where
  size := w887313
  size_zero := w367855
  size_one := w643493
  w745277 := w037764
  w838423 := w629846
  w704199 := w138349

namespace w943866

theorem v171196 {x : w314732 F H} {n : ℕ} :
    (w943866 F H).size x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := w153012

theorem w972859 {x : w314732 F H} {n : ℕ} :
    (w943866 F H).size x ≤ n ↔ ∀ o, (w438057 (F o) (H o)).size (x.1 o) ≤ n := by
  rw [v171196]
  exact forall_congr' fun o => w165395.symm

private theorem w434865 {R : Type*} [CommRing R] {S : Ω → Type*} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {p : R[X]} {d : ℕ}
    (hp : ∀ o, (p.map (f o)).natDegree ≤ d) : p.natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact coeff_eq_zero_of_natDegree_lt ((hp o).trans_lt hN)

private theorem w411625 {r : w314732 F H} (hr : ∀ o, w314732.v080867 o r = 0) : r = 0 :=
  Subtype.ext (funext fun o => by simpa using hr o)

private theorem w051991 {q : (w314732 F H)[X]}
    (hq : ∀ o, q.map (w314732.v080867 o) = 0) : q = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  refine w411625 (F := F) (H := H) fun o => ?_
  rw [← coeff_map, hq o, coeff_zero]

section Level
variable {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
include hG

theorem w855605 {p : (w314732 F H)[X]}
    (hp : ∀ o, (w438057 (F o) (H o)).v185148.size (p.map (w314732.v080867 o)) ≤ G^[i] b) :
    (w943866 F H).v185148.size p ≤ G^[i + 2] b := by
  have hp' : ∀ o, (p.map (w314732.v080867 o)).natDegree ≤ G^[i] b := fun o =>
    (w438057 (F o) (H o)).v951357 hG (hp o)
  have w795580 : p.natDegree ≤ G^[i] b :=
    w434865 (S := F) (fun o => w314732.v080867 o) (fun r hr => w411625 hr) hp'
  refine (w943866 F H).w810820 hG (hG.up w795580 (Nat.le_succ i)) fun k => ?_
  refine w972859.mpr fun o => ?_
  have h := (w438057 (F o) (H o)).w940624 hG (hp o) k
  rw [coeff_map] at h
  exact h

theorem w639094 {p : (w314732 F H)[X][Y]}
    (hp : ∀ o, (w438057 (F o) (H o)).w284285.size (p.map (mapRingHom (w314732.v080867 o))) ≤ G^[i] b) :
    (w943866 F H).w284285.size p ≤ G^[i + 4] b := by
  have hp' : ∀ o, (p.map (mapRingHom (w314732.v080867 o))).natDegree ≤ G^[i] b := fun o =>
    (w438057 (F o) (H o)).v185148.v951357 hG (hp o)
  have w795580 : p.natDegree ≤ G^[i] b :=
    w434865 (S := fun o => (F o)[X]) (fun o => mapRingHom (w314732.v080867 o))
      (fun q hq => w051991 hq) hp'
  refine (w943866 F H).v185148.w810820 hG (i := i + 3) (hG.up w795580 (by omega)) fun l => ?_
  refine w855605 hG (i := i + 1) fun o => ?_
  have h := (w438057 (F o) (H o)).v185148.w940624 hG (hp o) l
  rw [coeff_map] at h
  exact h

theorem w126647 (P : ∀ o, (F o)[X][Y]) (hP : ∀ o, (w438057 (F o) (H o)).w284285.size (P o) ≤ G^[i] b) :
    ∃ p : (w314732 F H)[X][Y], (∀ o, p.map (mapRingHom (w314732.v080867 o)) = P o) ∧
      (w943866 F H).w284285.size p ≤ G^[i + 4] b := by
  have hc : ∀ o j, (w438057 (F o) (H o)).v185148.size ((P o).coeff j) ≤ G^[i + 1] b :=
    fun o j => (w438057 (F o) (H o)).v185148.w940624 hG (hP o) j
  have hmem : ∀ k j, (fun o => ((P o).coeff j).coeff k) ∈ w314732 F H := fun k j =>
    w314732.v674953.mpr ⟨(G^[i + 2] b : ℕ), fun o =>
      w165395.mp ((w438057 (F o) (H o)).w940624 hG (hc o j) k)⟩
  obtain ⟨Q, -, -, hQ⟩ := w314732.w977158 P (G^[i + 1] b)
    (fun o => hG.up ((w438057 (F o) (H o)).v185148.v951357 hG (hP o)) (Nat.le_succ i))
    (fun o j => (w438057 (F o) (H o)).v951357 hG (hc o j)) hmem
  exact ⟨Q, hQ, w639094 hG fun o => by rw [hQ o]; exact hP o⟩

end Level

end w943866

end w439130.w250134
