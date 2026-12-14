import P.M53901

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.Box
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w548609

theorem w351798 (K : Type) [CommRing K] :
    w837720 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem w892656 (A : v166225) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.v968609 U) (h' : A.v968609 U') :
    A.B.w546686 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.w530411 U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.w530411 U') (v747052.v968609.w530411 h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem w907911 (A : v166225) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.w546686 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.w530411 U') =
      (A.B.pl P).T.rel (A.B.w199037 P (U ⊔ U')) (A.B.w199037 P U ⊔ A.B.w199037 P U') := by
  rw [w585747.w546686, w351798, v747052.Sub.w182493, A.B.w789482, v747052.Sub.w182493]
  simp only [v747052.Sub.v117787]

theorem w705522 (A : v166225) (P : A.w682678) (U U' : A.M.Sub Unit) :
    w919496.v560712 (A.v040221 P (U ⊔ U')) (A.v040221 P U ⊔ A.v040221 P U') =
      ((A.v163401 P).M.rel (A.v040221 P (U ⊔ U')) (A.v040221 P U ⊔ A.v040221 P U')).toReal := by
  have le : A.v040221 P U ⊔ A.v040221 P U' ≤ A.v040221 P (U ⊔ U') := (A.v040221 P).mono.le_map_sup U U'
  rw [w322504.w217093 le, w322504.w462199 le]

theorem w442646 (A : v166225) (P : A.w682678) (U U' : A.M.Sub Unit) :
    w919496.v560712 (A.v040221 P (U ⊓ U')) (A.v040221 P U ⊓ A.v040221 P U') =
      w919496.v560712 (A.v040221 P (U ⊔ U')) (A.v040221 P U ⊔ A.v040221 P U') := by
  have le₁ : A.v040221 P U ⊔ A.v040221 P U' ≤ A.v040221 P (U ⊔ U') := (A.v040221 P).mono.le_map_sup U U'
  have le₂ : A.v040221 P (U ⊓ U') ≤ A.v040221 P U ⊓ A.v040221 P U' := (A.v040221 P).mono.map_inf_le U U'
  rw [w919496.w640794, w322504.w217093 le₁, w322504.w217093 le₂]
  have above := w919496.w391512 U U'
  have below := w919496.w391512 (A.v040221 P U) (A.v040221 P U')
  simp only [w322504.w230914, A.w884336] at above below ⊢
  linarith

theorem v812981 (A : v166225) {U U' : A.M.Sub Unit} (h : A.v968609 U) (h' : A.v968609 U') (P : Nat.Primes)
    (s : Finset (A.v129527 →+* v608917 P)) :
    ∑ τ ∈ s, w919496.v560712 (A.v040221 ⟨P, τ⟩ (U ⊔ U')) (A.v040221 ⟨P, τ⟩ U ⊔ A.v040221 ⟨P, τ⟩ U') ≤ A.dim * A.B.w640768 P U U' := by
  have bound := A.B.w738573 P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.w530411 U')
  have fin := w892656 A P h h'
  rw [← w585747.w546686] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => w322504.w306537 _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    w907911] at real
  simp only [w351798, v747052.Sub.w182493, A.B.w099784, v747052.Sub.v117787] at real
  rw [Finset.sum_congr rfl fun τ _ => w705522 A ⟨P, τ⟩ U U']
  exact real

end w548609

open w548609 in
theorem w859929 : w548609 := by
  intro A U U' h h'
  have sup : A.w098372 (fun P => w919496.v560712 (A.v040221 P (U ⊔ U')) (A.v040221 P U ⊔ A.v040221 P U')) (fun ℓ => A.B.w640768 ℓ U U') :=
    ⟨fun P => by simp only [w705522]; exact ENNReal.toReal_nonneg, v812981 A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [w442646] using sup

end w439130.w906888.v602443.Box
