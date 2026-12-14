module
public import P.M70160
public import P.M06917
public import P.M16958
public import P.M13029

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

set_option maxHeartbeats 800000 in
theorem w757103 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    w.w913560 ω S G → w.w809109 ≤ w046264 → 2 ≤ w046264 → Real.log S ≤ w046264 → (∀ P ∈ ω.S, Real.log P ≤ w046264) →
    w046264 ^ c ≤ S → 100 * w046264 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ w046264 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    w.w323743 ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U) β (fun _ => q₁) (l * w046264 ^ c₀) (200 / S) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => (w054048 η (μ / l)).toNNReal) β
      (fun _ => q) (l * w046264 ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := w178017.w836834 L c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω β S G w046264 l η q q₁ _ _ U hreg w916902 hL w862524 hPL hLc w147088 w285604 w726199 w145009 w802636 hη w807206 w794970 hl hP w604799 w225485
    hq₁ w262958 w721042 w819670 h
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have w831488 : (1 : ℝ) ≤ w046264 := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have w884160 : 10000 * w046264 ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have w683911 : w046264 ≤ S := by nlinarith
  have w009070 : w046264 ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ w831488 (by omega)) hLc
  have w129128 : (1 : ℝ) ≤ w046264 ^ c₁ := one_le_pow₀ w831488
  have w938736 : 2 * S ^ 30 ≤ l := by
    have w687945 : (2 : ℝ) ≤ S ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * S ^ 30 ≤ S ^ 30 * S ^ 30 := by nlinarith
      _ = S ^ 60 := by ring
      _ ≤ l := w285604
  have w577106 : (q₁ : ℝ) = q * ⌈S ^ 20⌉₊ := by rw [hq₁]; push_cast; ring
  have w985840 : (q : ℝ) * S ^ 20 ≤ q₁ := by
    rw [w577106]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have w467446 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁ := by
    intro P hP'
    have h1 := w225485 P hP'
    have w739633 : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 w739633
      _ ≤ q₁ := w985840
  obtain ⟨f, hfm, hfb, hf, w411594⟩ := hc₁ w ω β S G w046264 l η q₁ U hreg w916902 hL w862524 hPL w009070 w147088 w285604 w726199 w145009 w802636
    hη w807206 w794970 hl hP w467446 w262958 w721042 w819670 h
  have w982261 : 1 / η ≤ S := w794970.trans w683911
  have w463900 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans w683911
  have w716695 : w.w323743 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨w802636, fun P hP' => ?_⟩
    have := w467446 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have w739633 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have w308160 : (0 : ℝ) ≤ l := by linarith
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 w308160
  have w604852 : l * w046264 ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left w009070 w308160
  have hB : l * w046264 ^ c₁ ≤ G := by nlinarith
  have hB' : l * w046264 ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have w257914 : w046264 ≤ w046264 ^ 2 := by nlinarith
  have w876318 : 702 * w046264 ≤ S := by linarith [w884160, w257914, sq_nonneg w046264]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have w552430 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have w681963 : 700 / S + 2 / S ≤ 1 := by rw [w552430, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [w552430]
    have h1 : 1 / η * (702 / S) ≤ w046264 * (702 / S) := by
      apply mul_le_mul_of_nonneg_right w794970; positivity
    have h2 : w046264 * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := w178017.w917619 (l := l) hreg hη w807206 w982261 w463900 w604799 w716695 w985840 hfm hfb hf hB hB' he w681963
    hce w411594
  have w167635 : (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => (w054048 η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => (w891696 η (μ / l)).toNNReal := rfl
  rw [w167635]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ w046264 ^ 2 := by nlinarith
    have w966046 : (0 : ℝ) ≤ l * w046264 ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * w046264 ^ c₁ := le_trans w938736 (le_mul_of_one_le_right w308160 w129128)
    have h2 : l * w046264 ^ c₁ * 2 ≤ l * w046264 ^ c₁ * w046264 ^ 2 := mul_le_mul_of_nonneg_left hL2 w966046
    have h3 : l * w046264 ^ c₁ + 2 * S ^ 30 ≤ l * w046264 ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * w046264 ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * w046264 ^ (c₁ + 2)) := by gcongr
      _ = l * w046264 ^ (c₁ + 2) / η := by ring
  · have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    have w004267 : (702 : ℝ) + η ≤ 900 := by linarith only [w807206]
    have w223001 : (0 : ℝ) ≤ η * S := mul_nonneg hη.le hS0.le
    exact div_le_div_of_nonneg_right w004267 w223001

end w883580.Field.v690086
