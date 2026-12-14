import Mathlib
import P.M28223
import P.M62824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726

open scoped Polynomial

noncomputable section

def w825720 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (l : AlgebraicClosure K) :
    Prop :=
  ∃ w775528 : WeierstrassCurve.VariableChange (AlgebraicClosure K),
    w775528 • W.baseChange (AlgebraicClosure K) = w651222 l

def w139480 (d : ℕ) (hl : ℝ) (N : ℕ) : ℕ :=
  ⌈36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ)))⌉₊

def w759330 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), w825720 W l → ¬ w203433 W → w434398 W N →
      N ≤ w139480 (Module.finrank ℚ K) (v818239 l) N ^ 90

def v354052 (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def w069397 (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure v885827 (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  w950841 : v354052 L1
  w244363 : v354052 L2
  w646646 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  w924319 : w069397 L1 (v150566 l) = f l

namespace v885827

variable {l : ℂ} (Λ : v885827 l)

def N : ℕ := Λ.M.det.natAbs

def w683382 (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def w249014 (i : Fin 4) : ℂ[X] := w069397 (Λ.w683382 i) (v150566 l)

def v617636 (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.w683382 i) z - v150566 l / 3

def v325544 (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.w683382 i) z / 2

def v034202 (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.v617636 i (z i)) (fun i => Λ.v325544 i (z i))

def w722624 : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def v918797 : Fin 8 → ℂ := Λ.v034202 fun i => Λ.w722624 i / 2

def w156585 : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.w683382 i).lattice.toAddSubgroup

def w309980 : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def w925005 : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' Λ.w309980)

def w247127 : Fin 4 → ℂ := fun k => Λ.w309980 k 0

def w187560 : Fin 4 → ℂ := fun k => Λ.w309980 k 1

end v885827

abbrev w704041 : Type := MvPolynomial (Fin 8) ℂ

def w139685 (i : Fin 4) : w704041 := MvPolynomial.X (Fin.castAdd 4 i)

def w491099 (i : Fin 4) : w704041 := MvPolynomial.X (Fin.natAdd 4 i)

def w843103 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] w704041 := MvPolynomial.rename (Fin.castAdd 4)

namespace v885827

variable {l : ℂ} (Λ : v885827 l)

def w175369 (i : Fin 4) : Derivation ℂ w704041 w704041 :=
  (2 * w491099 i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (w139685 i) (Polynomial.derivative (Λ.w249014 i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def w269440 (v : Fin 4 → ℂ) : Derivation ℂ w704041 w704041 := ∑ i, v i • Λ.w175369 i

def w635076 (κ : Fin 2 → ℕ) : w704041 → w704041 :=
  (⇑(Λ.w269440 Λ.w247127))^[κ 0] ∘ (⇑(Λ.w269440 Λ.w187560))^[κ 1]

end v885827

def w407988 (ℓ : ℕ) : ℕ := ℓ ^ 14

def w445784 (ℓ : ℕ) : ℕ := 2 * 10 ^ 5 * w407988 ℓ ^ 2

def w619250 {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def v750528 {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * v818239 l1 + 26 * Real.log (6 * (N : ℝ))

def w098713 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.w249014 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (w619250 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ v750528 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
      ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < w407988 ℓ) ∧
        ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < w445784 ℓ →
          MvPolynomial.aeval Λ.v918797 (Λ.w635076 κ (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F))) = 0

def w588623 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (D T : ℕ), 9 * ((144 * D) ^ 2 + 1) < T →
    ∀ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 → (∀ i, F.degreeOf i < D) →
      (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.v918797 (Λ.w635076 κ (w843103 F)) = 0) →
      (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
        Λ.N ≤ (144 * D) ^ 6

def w222283 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), w825720 W l → v818239 l ≤ v818239 W.j + 10

def w678746 : Prop :=
  ∀ N : ℕ, 1 ≤ N → Real.log (6 * (N : ℝ)) ≤ 180 * (6 * (N : ℝ)) ^ ((1 : ℝ) / 180)

def v155653 : Prop := w759330 → w222283 → w678746 → w827482 (10 ^ 1800) 180

theorem w272052 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 9 * ((144 * w407988 ℓ) ^ 2 + 1) < w445784 ℓ := by
  have hD : 1 ≤ w407988 ℓ ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hℓ)
  unfold w445784
  rw [mul_pow]
  omega

theorem v827238 (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * w407988 ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold w407988
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

theorem w294409 {l : ℂ} (Λ : v885827 l) : Λ.w722624 ∈ Λ.w925005 := by
  refine ⟨![Λ.L2.ω₁, Λ.L2.ω₂], ?_⟩
  ext k
  fin_cases k <;>
    simp [v885827.w722624, v885827.w309980, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Λ.w646646, Λ.hM1]

theorem w394205 {l : ℂ} (Λ : v885827 l) : Λ.w722624 ∈ Λ.w156585 := by
  intro k _
  fin_cases k <;> simp [v885827.w722624, v885827.w683382, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice]

end

end w733392.w556726
