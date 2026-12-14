module
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.Localization
public import P.M87506

@[expose] public section

noncomputable section

namespace w439130.w611278

open TensorProduct

theorem w043700 {R S : Type*} [CommRing R] [CommRing S] (f : R ≃+* S)
    {r : R} (hr : f r ∈ nonZeroDivisors S) : r ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_left] at hr ⊢
  intro y hy
  apply f.injective
  rw [map_zero]
  exact hr _ (by rw [← map_mul, hy, map_zero])

theorem w370361 {B A : Type} [CommRing B] [CommRing A]
    [IsDomain A] [CharZero A] [Algebra B A] [Algebra.FiniteType ℤ A] {x : A} (hx : x ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] B) L] [Algebra B L]
      (S : Submonoid (k ⊗[ℤ] B)) [IsLocalization S L], (N : k) ≠ 0 →
      (∀ b : B, algebraMap B L b = algebraMap (k ⊗[ℤ] B) L (1 ⊗ₜ b)) →
        (1 : L) ⊗ₜ[B] x ∈ nonZeroDivisors (L ⊗[B] A) := by
  obtain ⟨a, ha, H⟩ := w729997.w481076 (A := ℤ) (R := A)
    (mem_nonZeroDivisors_of_ne_zero hx)
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, fun k L _ _ _ _ S _ hN w482950 ↦ ?_⟩
  have hk : IsUnit (algebraMap ℤ k a) := by
    rw [eq_intCast]
    refine IsUnit.mk0 _ ?_
    intro h0
    apply hN
    rcases Int.natAbs_eq a with h | h
    · have h' := congrArg (Int.cast : ℤ → k) h
      rw [h0, Int.cast_natCast] at h'
      exact h'.symm
    · have h' := congrArg (Int.cast : ℤ → k) h
      rw [h0, Int.cast_neg, Int.cast_natCast] at h'
      exact neg_eq_zero.mp h'.symm
  have H₀ := H k hk
  let _ : Algebra B (k ⊗[ℤ] B) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower B (k ⊗[ℤ] B) L := IsScalarTower.of_algebraMap_eq fun b ↦ w482950 b
  have : Module.Flat (k ⊗[ℤ] B) L := IsLocalization.flat L S
  let e₂ : (k ⊗[ℤ] B) ⊗[B] A ≃+* k ⊗[ℤ] A :=
    ((Algebra.TensorProduct.comm B (k ⊗[ℤ] B) A).trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.commRight ℤ B k).symm).trans
        (Algebra.TensorProduct.cancelBaseChange ℤ B B A k))).toRingEquiv.trans
      (Algebra.TensorProduct.comm ℤ A k).toRingEquiv
  have h₂ : ((1 : k ⊗[ℤ] B) ⊗ₜ[B] x) ∈ nonZeroDivisors ((k ⊗[ℤ] B) ⊗[B] A) := by
    refine w043700 e₂ ?_
    convert H₀ using 1
    simp [e₂, Algebra.TensorProduct.one_def]
  set g : (k ⊗[ℤ] B) ⊗[B] A := (1 : k ⊗[ℤ] B) ⊗ₜ[B] x
  have hinj : Function.Injective (LinearMap.mulLeft (k ⊗[ℤ] B) g) := fun y z h ↦ by
    have h' : g * (y - z) = 0 := by
      rw [mul_sub, sub_eq_zero]; exact h
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp h₂ _ h')
  have hL := Module.Flat.lTensor_preserves_injective_linearMap (M := L) _ hinj
  have key : ∀ y : L ⊗[k ⊗[ℤ] B] ((k ⊗[ℤ] B) ⊗[B] A),
      (LinearMap.mulLeft (k ⊗[ℤ] B) g).lTensor L y = (1 ⊗ₜ g) * y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c z => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  have h₁ : ((1 : L) ⊗ₜ g) ∈ nonZeroDivisors (L ⊗[k ⊗[ℤ] B] ((k ⊗[ℤ] B) ⊗[B] A)) := by
    rw [mem_nonZeroDivisors_iff_left]
    intro y hy
    apply hL
    rw [map_zero, key, hy]
  let e₁ := Algebra.TensorProduct.cancelBaseChange B (k ⊗[ℤ] B) L L A
  refine w043700 e₁.symm.toRingEquiv ?_
  convert h₁ using 1
  show e₁.symm (1 ⊗ₜ x) = _
  simp [e₁, g]

theorem w287697 {k P Q : Type} [Field k] [CommRing P] [Algebra k P] [CommRing Q]
    [Algebra P Q] {q : Polynomial k} (hq : q.Separable) {u : P} (hu : Polynomial.aeval u q = 0) {ω : k}
    (hω : q.IsRoot ω) (hs : Function.Surjective (algebraMap P Q))
    (hk : RingHom.ker (algebraMap P Q) = Ideal.span {u - algebraMap k P ω}) :
    ∃ e : P, IsLocalization.Away e Q := by
  set q₁ := q /ₘ (Polynomial.X - Polynomial.C ω)
  have hfac : (Polynomial.X - Polynomial.C ω) * q₁ = q :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω
  have hc : q₁.eval ω ≠ 0 := by
    have h := hq.aeval_derivative_ne_zero (x := ω) (by rw [Polynomial.coe_aeval_eq_eval]; exact hω)
    rw [← hfac] at h
    simpa [Polynomial.derivative_mul] using h
  obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := q₁) (a := ω)
  set c := q₁.eval ω
  set d : P := u - algebraMap k P ω
  set s : P := algebraMap k P c⁻¹ * Polynomial.aeval u r
  set e : P := 1 + d * s with w878028
  have w836431 : Polynomial.aeval u q₁ = algebraMap k P c + d * Polynomial.aeval u r := by
    have h := congrArg (Polynomial.aeval u) hr
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h
    rw [← h]; ring
  have hde : d * Polynomial.aeval u q₁ = 0 := by
    have h := congrArg (Polynomial.aeval u) hfac
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h
    rw [hu] at h
    exact h
  have he : e = algebraMap k P c⁻¹ * Polynomial.aeval u q₁ := by
    rw [w836431, mul_add, ← map_mul, inv_mul_cancel₀ hc, map_one, w878028]
    ring
  have w625360 : d * e = 0 := by
    rw [he, mul_left_comm, hde, mul_zero]
  have w094532 : IsIdempotentElem e := by
    have h : e * e = e + d * e * s := by
      conv_lhs => rw [w878028]
      ring
    rw [IsIdempotentElem, h, w625360, zero_mul, add_zero]
  refine ⟨e, IsLocalization.away_of_isIdempotentElem w094532 ?_ hs⟩
  rw [hk]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨d, by rw [sub_mul, one_mul, mul_comm, w625360, sub_zero]⟩
  · rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨-s, by rw [w878028]; ring⟩

end w439130.w611278
