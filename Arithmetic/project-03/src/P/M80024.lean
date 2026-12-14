module
public import P.M21692

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 Polynomial
open scoped Polynomial.Bivariate

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}

theorem w878708 {a : R.w946951} (ha : R.w978319 a ≠ 0) : IsUnit a := by
  have hle : R.v055553 (algebraMap k L a) ≤ 1 := w800039.1 a.2
  have hlt : ¬ R.v055553 (algebraMap k L a) < 1 := by
    rw [← w990298 a.2, w203673]
    exact ha
  have h1 : R.v055553 (algebraMap k L a) = 1 := le_antisymm hle (not_lt.1 hlt)
  have ha0 : (a : k) ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (a : k)⁻¹ ∈ R.w946951 := by
    rw [ValuationSubring.mem_comap, w800039, map_inv₀, map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem w598179 {P : F[X][Y]} (hP : ∀ j i, algebraMap F L ((P.coeff j).coeff i) ∈ R.W) :
    ∃ P' : R.w946951[X][Y], P'.map (mapRingHom (algebraMap R.w946951 k)) = P.map (mapRingHom (algebraMap F k)) := by
  refine w504941 fun j i => ?_
  rw [coeff_map, coe_mapRingHom, coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact hP j i

omit [Algebra F L] [IsScalarTower F k L] in
theorem w008500 {P : F[X][Y]} {P' : R.w946951[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.w946951 k)) = P.map (mapRingHom (algebraMap F k))) (j i : ℕ) :
    ((P'.map (mapRingHom R.w978319)).coeff j).coeff i = R.w593247 (algebraMap F k ((P.coeff j).coeff i)) := by
  have e := congrArg (fun Q : k[X][Y] => (Q.coeff j).coeff i) h
  simp only [coeff_map, coe_mapRingHom] at e
  rw [coeff_map, coe_mapRingHom, coeff_map, ← e]
  exact (w203673 _).symm

theorem w588838 {P : F[X][Y]} {P' : R.w946951[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.w946951 k)) = P.map (mapRingHom (algebraMap F k))) (x y : K) :
    algebraMap K L (aevalAeval x y P) = aevalAeval (algebraMap K L x) (algebraMap K L y) P' := by
  rw [w381020, ← w813183 (B := k), ← h, w813183]

end v760493

end w439130.w250134
