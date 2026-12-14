module

public import P.M65327
public import P.M23067
public import P.M74842

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v811615

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w906891 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (κ : ℝ≥0),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → κ * R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → κ * D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ κ → κ ≤ 100 → (∀ α j k, κ * P α j k ≤ 1) →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η (w773381 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + w480636) (κ * o + w480636)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w773381 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := w920300.w502244.w705097
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 κ hT he hSup hP w100591 hz w922698 hcard hr hR w439582
    hD hq hlo w275866 w617200 hU h1 w715732 w857107 s
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.w890057
  have hS : (100 : ℝ) ≤ S := hr.w414919
  have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast h1
  have w385909 : (κ : ℝ) ≤ 100 := by exact_mod_cast w715732
  have hR' : R ≤ S₁ / 2 := by
    rcases le_or_gt 0 R with h0 | h0
    · nlinarith
    · linarith
  have hD' : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with h0 | h0
    · nlinarith
    · have : (0 : ℝ) ≤ S / 10 ^ 10 := by positivity
      linarith
  have w034648 : ∀ α, (w773381 κ P α).v364617 m k₀ k₁ := by
    intro α
    obtain ⟨w860464, h2', w977972, w110434⟩ := hP α
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k a b hab
      show κ * P α b k ≤ κ * P α a k
      exact mul_le_mul_of_nonneg_left (w860464 k hab) (by positivity)
    · intro j k
      exact w857107 α j k
    · intro j k hj
      show κ * P α j k = 0
      rw [w977972 j k hj, mul_zero]
    · intro j k w713276
      refine w110434 j k fun h0 => w713276 ?_
      show κ * P α j k = 0
      rw [h0, mul_zero]
  have w739943 : (κ : ℝ) ≤ S₁ := by linarith
  have w544534 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have w502008 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [w502008] at hle
    have w607438 : (101 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  exact hc κ hT he hSup hP w100591 hz w922698 hcard hr hR' w439582 hD' hq hlo w275866 hU w034648 w739943 w544534 w617200 s

end w920300.v468098.v811615
