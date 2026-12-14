module
public import P.M22304
public import P.M23551

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem w250747 (hE : w179665) (hA : w040984) (hL : w034067)
    (hT : w254099) {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair}
    {k : ℕ} {B : Set ℂ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0) (hf : w669086 f a)
    (hP : w486777 (Gamma0 M) a c L) (hB : B.Countable) (hk : ∀ w ∉ B, w703991 M a c L k w) :
    (k : ℝ) * w584664 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f := by
  have : NeZero M := ⟨by omega⟩
  set s : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fd
  set S : SL(2, ℤ) ⧸ Gamma0 M → ℂ → ℝ≥0∞ := fun σ w =>
    ((s ∩ (fun z : ℂ => (c : ℂ) * w924160 a ((σ.out)⁻¹ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)
  have w423081 := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    w022399 hE hA f hM hc ha hf ((σ.out)⁻¹)
  have hmeas : AEMeasurable (fun w => ∑' σ, S σ w) :=
    AEMeasurable.tsum fun σ => (w423081 σ).1
  have hae : ∀ᵐ w : ℂ, (k : ℝ≥0∞) ≤ ∑' l : L.lattice, ∑' σ, S σ (w + l) := by
    have h0 : volume B = 0 := hB.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact w284243 hP (hk w hw)
  have w424023 := (hL L (fun w => ∑' σ, S σ w) k hmeas).1 hae
  have hint : ∫⁻ w, ∑' σ, S σ w =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * ENNReal.ofReal (w105180 f) := by
    rw [lintegral_tsum fun σ => (w423081 σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => (w423081 σ).2
  have hP0 : 0 ≤ w105180 f :=
    finsum_nonneg fun σ => integral_nonneg fun z => sq_nonneg _
  have w819175 : 0 ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 := by positivity
  rw [hint, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul w819175, ENNReal.ofReal_le_ofReal_iff (mul_nonneg w819175 hP0)] at w424023
  exact w424023

end w387988
