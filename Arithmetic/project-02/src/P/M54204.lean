import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

theorem w291426 {k L : Type} [Field k] [Field L] [Algebra k L] (σ : k →+* ℂ)
    (m : ℕ) (hm : 0 < m) (s t : L) : w588337 σ (m * 2) (s ^ 2) t = w588337 σ m s t := by
  unfold w588337
  congr 1
  funext T
  congr 1
  funext χ
  rw [map_pow, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem w914523 {L : Type} [Field L] [Algebra w687479 L] (x : L)
    (hx : IsAlgebraic w687479 x) :
    x ∈ (algebraMap w687479 L).range := by
  rw [← minpoly.natDegree_eq_one_iff]
  have hi := minpoly.irreducible hx.isIntegral
  have := IsAlgClosed.degree_eq_one_of_irreducible w687479 hi
  exact Polynomial.natDegree_eq_of_degree_eq_some this

theorem w072394 : w728667 := by
  intro w594491 hSK w511750 w226245 w601432 E K _ _ _ _ _ _ C j w859525 F _ _ n P X σ m w890316 hX φ hφ w749115
  obtain ⟨t, ht⟩ := w890316 _ hX
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap w687479 K).comp (algebraMap E w687479)).toAlgebra
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (w859525.1 a).symm
  have : IsScalarTower E w687479 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w384548 := (hSK.w395860 E C).1
  have w592256 : Transcendental E t := by
    intro h
    have h1 : IsAlgebraic E (algebraMap C.field K t) := h.algebraMap
    have h2 : IsAlgebraic w687479 X.x := by
      rw [← ht]
      exact h1.extendScalars (algebraMap E w687479).injective
    obtain ⟨c, hc⟩ := w914523 X.x h2
    have h3 := X.hD
    rw [← hc, Derivation.map_algebraMap] at h3
    exact zero_ne_one h3
  obtain ⟨d, -, w811978, -⟩ := w511750 E C t w592256
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
    have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
    have key := congrArg δ.liftKaehlerDifferential (w811978 a)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hδ, hδ] at key
    rw [key, Algebra.smul_def]
    have ht' : algebraMap C.field K t = X.x := ht
    rw [ht', X.hD, mul_one]
  have main : ∀ m', 2 ≤ m' → ∀ ψ : C.field, w588337 σ m' (j ψ) X.x ≤ 1 →
      w837924 P X σ m' (j ψ) := by
    intro m' hm' ψ hψ
    have hadj : adjoin w687479 (Set.range (algebraMap C.field K)) = ⊤ := w859525.2
    have w978978 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, ht⟩
    have w681542 : w588337 (σ.comp (algebraMap E w687479)) m' ψ t ≤ 1 := by
      rw [← w601432 E K C j w859525 σ m' ψ t, ht]
      exact hψ
    exact w226245 E C.field w384548 K X d hadj w978978 hXD F n P σ m' ψ t hm' ht w890316 w681542
  obtain ⟨φ₀, rfl⟩ := hφ
  refine ⟨fun hm => main m hm φ₀ w749115, fun hm => ?_⟩
  rw [← map_pow]
  refine main (m * 2) (by omega) (φ₀ ^ 2) ?_
  rw [map_pow, w291426 σ m hm]
  exact w749115

end w439130.w893729.w303889
