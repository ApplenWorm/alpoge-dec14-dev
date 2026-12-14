module
public import P.M88718

@[expose] public section

noncomputable section

namespace w439130.v648205.w626428
namespace v384566.w340436

open MvPolynomial
open scoped Polynomial

def w740144 : w260135 →ₐ[ℚ] ℚ[X][X] := aeval ![Polynomial.C Polynomial.X, Polynomial.X]

def w338474 : ℚ[X][X] →ₐ[ℚ] w260135 :=
  ((Polynomial.aeval (X 1 : w260135)).restrictScalars ℚ).comp
    (Polynomial.mapAlgHom (Polynomial.aeval (X 0 : w260135)))

theorem w518275 (d : ℚ[X]) : w338474 (Polynomial.C d) = Polynomial.aeval (X 0 : w260135) d := by
  simp [w338474]

theorem w784066 (f : w260135) : w338474 (w740144 f) = f := by
  have h : w338474.comp w740144 = AlgHom.id ℚ w260135 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [w740144, w338474]
  exact DFunLike.congr_fun h f

theorem w696897 (f : ℚ[X][X]) : w740144 (w338474 f) = f := by
  have h : w740144.comp w338474 = AlgHom.id ℚ ℚ[X][X] := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [w740144, w338474]
    · simp [w740144, w338474]
  exact DFunLike.congr_fun h f

def w177680 : w260135 ≃ₐ[ℚ] ℚ[X][X] :=
  AlgEquiv.ofAlgHom w740144 w338474 (AlgHom.ext w696897)
    (AlgHom.ext w784066)

theorem w797804 {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : ℚ[X][X]) (d : ℚ[X]), d ≠ 0 ∧ a * G + b * H = Polynomial.C d := by
  by_cases h0 : G.natDegree = 0
  · refine ⟨1, 0, G.coeff 0, ?_, ?_⟩
    · intro h
      apply hG.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
    · rw [one_mul, zero_mul, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
  · have hprim := hG.isPrimitive h0
    have hirr : Irreducible (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) :=
      hprim.irreducible_iff_irreducible_map_fraction_map.1 hG
    have hnd : ¬ G.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣
        H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) := fun h =>
      hGH ((hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing ℚ[X])).2 h)
    obtain ⟨u, v, huv⟩ := hirr.coprime_iff_not_dvd.2 hnd
    obtain ⟨b₁, hb₁, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) u
    obtain ⟨b₂, hb₂, w573381⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) v
    refine ⟨Polynomial.C b₂ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) u,
      Polynomial.C b₁ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) v, b₁ * b₂,
      mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
    apply Polynomial.map_injective (algebraMap ℚ[X] (FractionRing ℚ[X]))
      (IsFractionRing.injective _ _)
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu w573381
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, w573381, map_mul]
    linear_combination (Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₁) *
      Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₂)) * huv

theorem w865322 {G H : w260135} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : w260135) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 0 : w260135) r := by
  have hG' : Irreducible (w177680 G) := hG.map w177680
  have w182306 : ¬ w177680 G ∣ w177680 H := fun h => hGH (by
    simpa using map_dvd w177680.symm h)
  obtain ⟨a, b, d, hd, h⟩ := w797804 hG' w182306
  refine ⟨w177680.symm a, w177680.symm b, d, hd, ?_⟩
  have h2 := congrArg w177680.symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h2
  rw [h2]
  exact w518275 d

theorem w402466 {G H : w260135} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : w260135) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 1 : w260135) r := by
  obtain ⟨a, b, r, hr, h⟩ := w865322 (G := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) G)
    (H := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) H)
    (hG.map (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)))
    (fun hd => hGH (by
      have hd' := map_dvd (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm hd
      rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd'))
  refine ⟨(renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm a,
    (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm b, r, hr, ?_⟩
  have h2 := congrArg (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
    ← Polynomial.aeval_algHom_apply] at h2
  rw [h2]
  simp [renameEquiv_symm]

theorem w984606 {G U : w260135} {p q : ℚ[X]} (hG : Irreducible G)
    (hpq : 0 < p.natDegree ∨ 0 < q.natDegree) (w161300 : aeval ![p, q] G = 0)
    (hU : aeval ![p, q] U = 0) : G ∣ U := by
  by_contra hGU
  have key : ∀ {r : ℚ[X]} {i : Fin 2}, r ≠ 0 →
      (∃ a b : w260135, a * G + b * U = Polynomial.aeval (X i) r) → (![p, q] i).natDegree = 0 := by
    rintro r i hr ⟨a, b, h⟩
    have h2 := congrArg (aeval ![p, q]) h
    rw [map_add, map_mul, map_mul, w161300, hU, mul_zero, mul_zero, add_zero,
      ← Polynomial.aeval_algHom_apply, aeval_X, ← Polynomial.comp_eq_aeval] at h2
    rcases Polynomial.comp_eq_zero_iff.1 h2.symm with h3 | ⟨-, h3⟩
    · exact absurd h3 hr
    · rw [h3, Polynomial.natDegree_C]
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := w865322 hG hGU
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := w402466 hG hGU
  have hp : p.natDegree = 0 := by simpa using key hr₀ ⟨a₀, b₀, h₀⟩
  have hq : q.natDegree = 0 := by simpa using key hr₁ ⟨a₁, b₁, h₁⟩
  omega

theorem w997866 {G B : w260135} (hG : Irreducible G) (w297803 : ¬ G ∣ B) :
    {z : ℤ × ℤ | val G z = 0 ∧ val B z = 0}.Finite := by
  have w432456 : ∀ {a b : w260135} {r : ℚ[X]} {i : Fin 2}, a * G + b * B = Polynomial.aeval (X i) r →
      ∀ z : ℤ × ℤ, val G z = 0 → val B z = 0 → r.eval (![(z.1 : ℚ), (z.2 : ℚ)] i) = 0 := by
    intro a b r i h z w137131 w670538
    have h2 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) h
    have w688451 : aeval ![(z.1 : ℚ), (z.2 : ℚ)] G = 0 := w137131
    have w347809 : aeval ![(z.1 : ℚ), (z.2 : ℚ)] B = 0 := w670538
    rw [map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, aeval_X,
      w688451, w347809, mul_zero, mul_zero, add_zero] at h2
    rw [← Polynomial.coe_aeval_eq_eval]
    exact h2.symm
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := w865322 hG w297803
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := w402466 hG w297803
  refine (((Polynomial.finite_setOfPred_isRoot hr₀).preimage
    (Int.cast_injective (α := ℚ)).injOn).prod
    ((Polynomial.finite_setOfPred_isRoot hr₁).preimage
      (Int.cast_injective (α := ℚ)).injOn)).subset ?_
  rintro z ⟨w137131, w670538⟩
  exact ⟨by simpa using w432456 h₀ z w137131 w670538, by simpa using w432456 h₁ z w137131 w670538⟩

end v384566.w340436

end w439130.v648205.w626428
