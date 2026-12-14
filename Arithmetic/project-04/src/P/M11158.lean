import Mathlib
import P.M28223
import P.M62824
import P.M45796

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

structure Frame (W : WeierstrassCurve K) where
  e : Fin 3 → AlgebraicClosure K
  s : AlgebraicClosure K
  root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0
  inj : Function.Injective e
  sq : s ^ 2 = e 1 - e 0

namespace Frame

variable (fr : Frame W)

def v407895 : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.v407895

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.v407895 * fr.s)

open Classical in
def v749107 : w300491 W → (w651222 fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (w651222 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def reorder (σ : Equiv.Perm (Fin 3)) : Frame W where
  e := fr.e ∘ σ
  s := Classical.choose (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)
  root i := fr.root (σ i)
  inj := fr.inj.comp σ.injective
  sq := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)

def w081232 : Frame W := fr.reorder (Equiv.swap 0 1)
def w273695 : Frame W := fr.reorder (Equiv.swap 1 2)

def w915899 (N : ℕ) (T : w300491 W) (n : ℕ) : AddSubgroup (w651222 fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.v749107 ((N / n) • T))

def H : ℝ := v818239 fr.lam + 1

end Frame

def w281531 {w131897 : Type*} [Field w131897] {V : WeierstrassCurve.Affine w131897} : V.Point → w131897
  | .zero => 0
  | .some _ y _ => y

def w646443 (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance w646443.v604026 {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (w646443 W) := by
  have : FiniteDimensional K (w646443 W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (w646443 W)).injective
          to_finiteDimensional := Module.Finite.trans K (w646443 W) }

theorem Frame.w976230 (fr : Frame W) (i : Fin 3) : fr.e i ∈ w646443 W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.w467429 (fr : Frame W) : w646443 W :=
  ⟨fr.lam, div_mem (sub_mem (fr.w976230 2) (fr.w976230 0)) (sub_mem (fr.w976230 1) (fr.w976230 0))⟩

def w064696 {E : Type*} [Field E] [CharZero E] (x : E) : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x}

def w925012 (fr : Frame W) (T : w300491 W) : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K (AlgebraicClosure K)) ∪ Set.range fr.e ∪
    {fr.s, fr.w081232.s, fr.w273695.s, w972207 (fr.v749107 T), w281531 (fr.v749107 T), w972207 (fr.w081232.v749107 T), w281531 (fr.w081232.v749107 T),
      w972207 (fr.w273695.v749107 T), w281531 (fr.w273695.v749107 T)})) (AlgebraicClosure K)

end Frames

section w262670

def w217070 {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.w034681 w 2 = 1 ∧ Core.w034681 w x = 1 ∧ Core.w034681 w (1 - x) = 1 ∧ Core.w034681 w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def v574918 (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def v574918.left (ι τ : F →+* L) : F →+* v574918 ι τ :=
  ι.codRestrict (v574918 ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ v574918 ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def v574918.right (ι τ : F →+* L) : F →+* v574918 ι τ :=
  τ.codRestrict (v574918 ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ v574918 ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end w262670

section w772755

def w192698 {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : w300491 W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, w670872 W σ T ∈ AddSubgroup.zmultiples T

def w782439 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], Nonempty (Frame W)

def w586409 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
    w192698 W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (w962158 fr.lam (fr.w915899 N T n)).coeff i ∈ w646443 W

def w096868 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
    w192698 W N T → ∀ fr : Frame W,
      w475315 (w646443 W) fr.w467429 ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def w459039 : Prop := w586409 ∧ w096868

def w367924 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ι : F →+* L),
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (w064696 lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (v574918 ι τ)),
          (p : 𝓞 (v574918 ι τ)) ∈ w.asIdeal ∧ w217070 w (v574918.left ι τ lam) (v574918.right ι τ lam) ∧
          ∀ a : F, Core.w034681 w (v574918.left ι τ a) ≤ 1 →
            Core.w034681 w (v574918.right ι τ a - v574918.left ι τ a) < 1)) ∧
    Real.log |(discr (w064696 lam) : ℝ)| ≤
      (Module.finrank ℚ (w064696 lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (w064696 lam)).natAbs.primeFactors, Real.log p

def w141515 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
    w192698 W N T → ∀ (fr : Frame W) (w496529 : ℕ), 1024 ≤ w496529 →
      v818239 fr.lam ≤ (Core.w229605 w496529 : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.w229605 w496529 : ℝ) ^ 9 ∨
        w280798 (w064696 fr.w467429) ≤ (Module.finrank ℚ (w646443 W) : ℝ) *
          (2 * (Core.w229605 w496529 : ℝ) + Real.log (6 * N) +
            (Module.finrank ℚ (w646443 W) : ℝ) * w475315 (w646443 W) fr.w467429 +
            (Module.finrank ℚ (w646443 W) : ℝ) ^ 3 *
              ((10 * fr.H + 50 * Real.log (6 * N)) / w496529 + (Core.w229605 w496529 : ℝ)))

def w931733 : Prop := w782439 → w096868 → w141515 → w361551

def w421781 : Prop := w361551 → w852176

end w772755

end

end w733392.F

