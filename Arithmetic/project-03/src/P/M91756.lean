module
public import P.M42305
public import P.M35192

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Complex w439130.w056416

variable {g : ℕ}

def w407475 (g M : ℕ) : Subalgebra ℚ (w951984 g) :=
  (w666587 g M).map (IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g))

def w165526 (g M : ℕ) : Subfield (w951984 g) :=
  Subfield.closure (w407475 g M : Set (w951984 g))

def w692956 (M : ℕ) (n : (w935068 g 2 → w935068 g M) → ℤ) : w034115 g :=
  ∑ σ, (n σ : w034115 g) * (w890875 M σ).1

def w923908 (t : w594081 g) : w951984 g :=
  if t = none then
    algebraMap (w034115 g) (w951984 g)
      (algebraMap ℂ (w034115 g) ((2 * Real.pi * I) ^ Fintype.card (w574215 g))⁻¹ * w969531 g ^ (2 * g + 3))
  else 1

def w200425 (t : w594081 g) : Derivation ℚ (w951984 g) (w951984 g) :=
  w923908 t •
    Derivation.w675239 (K := w951984 g)
      ((w999892.w459871 (w144373 g) (Pi.single t 1)).restrictScalars ℚ :
        Derivation ℚ (w034115 g) (w034115 g))

theorem w772568 (F : w594081 g → w034115 g) :
    (Matrix.of fun a j : w594081 g => w200425 a (algebraMap (w034115 g) (w951984 g) (F j))).det =
      algebraMap (w034115 g) (w951984 g) (w637918 F) := by
  have hentry : ∀ a j, w200425 a (algebraMap (w034115 g) (w951984 g) (F j)) =
      w923908 a * algebraMap (w034115 g) (w951984 g)
        (w999892.w459871 (w144373 g) (Pi.single a 1) (F j)) := by
    intro a j
    rw [w200425, Derivation.smul_apply, smul_eq_mul, Derivation.w369206]
    rfl
  have w841431 : (Matrix.of fun a j : w594081 g =>
      w200425 a (algebraMap (w034115 g) (w951984 g) (F j))) =
      Matrix.of fun a j => w923908 a *
        Matrix.transpose ((Matrix.of fun s t : w594081 g =>
          w999892.w459871 (w144373 g) (Pi.single t 1) (F s)).map (algebraMap (w034115 g) (w951984 g))) a j := by
    ext a j
    simp only [Matrix.of_apply, hentry, Matrix.transpose_apply, Matrix.map_apply]
  rw [w841431, Matrix.det_mul_column, Matrix.det_transpose, Fintype.prod_option]
  simp only [w923908, ↓reduceIte, Option.some_ne_none, Finset.prod_const_one, mul_one]
  rw [w637918, Algebra.smul_def, ← mul_assoc, w999892.v882934, map_mul _ _ (Matrix.det _),
    RingHom.map_det, RingHom.mapMatrix_apply]

theorem w296677 (M : ℕ) (n : (w935068 g 2 → w935068 g M) → ℤ) :
    w692956 M n ∈ w666587 g M := by
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact (w890875 M σ).2

theorem w860980 (g M : ℕ) :
    (w407475 g M : Set (w951984 g)) ⊆ w165526 g M :=
  Subfield.subset_closure

end w439130.w611278
