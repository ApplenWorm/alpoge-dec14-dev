import Mathlib
import P.M56924
import P.M36469
import P.M47005

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726

noncomputable section

def w270501 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.w249014 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (w619250 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ v750528 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * w407988 ℓ) ^ 6 ∧ Λ.N ≤ ℓ ^ 90

def w909322 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.w249014 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (w619250 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ v750528 l1 Λ.N →
    46000 ≤ w139480 (Module.finrank ℚ K1) (v818239 l1) Λ.N →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * w407988 (w139480 (Module.finrank ℚ K1) (v818239 l1) Λ.N)) ^ 6 ∧
        Λ.N ≤ w139480 (Module.finrank ℚ K1) (v818239 l1) Λ.N ^ 90

namespace w028667

theorem w305594 (F : MvPolynomial (Fin 4) ℤ) (D : ℕ) (hF : F ≠ 0)
    (hD : ∀ i, F.degreeOf i < D) :
    MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 ∧
      ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < D := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨?_, fun i => ?_⟩
  · intro w918091
    apply hF
    apply MvPolynomial.map_injective _ hinj
    rw [w918091, map_zero]
  · classical
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj,
      ← MvPolynomial.degreeOf_def]
    exact hD i

end w028667

theorem w387586 : w270501 := by
  intro l Λ ℓ K1 _ _ ι l1 r hι hg hh w848464 w788689 hβ
  obtain ⟨F, hF0, w995398, w612022⟩ := w725916 l Λ ℓ K1 ι l1 r hι hg hh w848464 w788689
  obtain ⟨w736210, w779249⟩ := w028667.w305594 F (w407988 ℓ) hF0 w995398
  have h1 : Λ.N ≤ (144 * w407988 ℓ) ^ 6 :=
    w188580 l Λ (w407988 ℓ) (w445784 ℓ) (w272052 ℓ (by omega)) _ w736210 w779249 w612022 hβ
  exact ⟨h1, h1.trans (v827238 ℓ (by omega))⟩

theorem w096509 : w909322 := by
  intro l Λ K1 _ _ ι l1 r hι hg hh w788689 hβ
  refine w387586 l Λ _ K1 ι l1 r hι hg hh ?_ w788689 hβ
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := Nat.cast_nonneg _
  have hc : 36000 * (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N ≤
      (w139480 (Module.finrank ℚ K1) (v818239 l1) Λ.N : ℝ) := Nat.le_ceil _
  rcases le_total 0 (v750528 l1 Λ.N) with hp | hn
  · nlinarith [mul_nonneg hd hp]
  · have : (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hn
    have hz : (0 : ℝ) ≤ (w139480 (Module.finrank ℚ K1) (v818239 l1) Λ.N : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end w733392.w556726
