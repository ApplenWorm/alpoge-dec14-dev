module

public import P.M66060
public import P.M99075
public import P.M80442
public import P.M97558

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w827452

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w549790 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0)
    (hA : w263960 ω S n fun _ (ν : κ × Fin (r + 1) × w.D) => A ν.1 ν.2.1)
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (w339513 : q₃ = q₂ * m) (w619423 : w524132 ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (w229122 : w323743 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃)
    (v : ℤ) (w573381 : 1 ≤ v ∧ v ≤ 3) (Z : κ × Fin (r + 1) → w131897 → w778835 w.D q₂)
    (U : κ × Fin (r + 1) → w131897 → w778835 w.D m) (hZU : w369767 (v908891 (fun o ν => Z ν o) fun o ν => U ν o))
    (w760178 : w036615) (w421561 : w760178.Is fun o ν => U ν o) (hoff : w760178.w490609 fun o ν => Z ν o) (ϱ : ℝ≥0)
    (w033741 : (ϱ : ℝ) ≤ S) (w041845 : ∀ P ∈ ω.S, ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E' : κ × Fin (r + 1) × w.D → w131897 → ZMod ((P : ℕ) ^ n),
      w883580.w098394 (v918804 S) E' (fun ν => w357961.w080701.w136914 (w257088 w q₂ m q₃ v Z U ν)) ∧
      ∀ E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
        w.w356504 P n (v918804 S) E (fun ν => w.w623945 1 (Z ν)) →
        dist (w920300.v493898.v815277 (w.A.res P) w760178 ϱ (w.v886128.v896483 P n (fun ν => A ν.1 ν.2.1) E'))
          (w855193 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := by
  classical
  obtain ⟨hSt, w275217, w683593⟩ := hA
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  obtain ⟨F₀, Q, ψ, w133356, hX, hH⟩ := w098394.w019026 hreg w339513 w619423 hm w229122 v w573381 Z U hZU hP
  refine ⟨_, hH, fun E hE => ?_⟩
  have h1 := w034946.w852830 hreg w339513 w275217 w619423 w229122 v Z U hZU w760178 w421561 hoff hP F₀ Q w133356 hX A
    (hSt P hP).1 ϱ w033741 (w041845 P hP) ψ
  have h2 := w189047.w101331 hreg hcard w619423 hP (w683593 P hP) Z F₀ Q U w133356 hX v A (hSt P hP).1 ϱ w033741
    (w041845 P hP) E hE
  have hS0 : (0 : ℝ) < S := by linarith
  have w574061 : S ^ (-5 : ℝ) = (S ^ 5)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have w499652 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h4 : (14 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 4]
  have w313032 : (S ^ 13)⁻¹ ≤ (S ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hfin : 7 * (S ^ 5)⁻¹ ≤ 1 / (2 * S) := by
    rw [show S ^ 5 = S * S ^ 4 by ring, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hS0.le]
  refine le_trans (dist_triangle _ _ _) (le_trans (add_le_add h1 h2) ?_)
  rw [w574061, w499652]
  linarith

end w920300.v493898.w827452
