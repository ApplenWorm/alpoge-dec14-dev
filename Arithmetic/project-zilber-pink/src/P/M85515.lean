module
public import P.M98476
public import P.M64671
public import P.M64356
public import P.M38048
public import P.M42796
public import P.M31533
public import P.M92685

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w429198
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

open Classical in
theorem w447928 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (w080981 : w.w451918 c sc g)
    (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : w904492.v999155 w.W.M k} {R B : ℝ}
    (hI : w450954 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B w696289.j w696289.τ w696289.b k w696289.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * w225675 (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * w696289.w237649 + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * w696289.w237649 - 2 * k * w696289.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ w225675 (D.v565840.v892529 (0, 1)) ^ 2 ∧
    D.v565840.v201174 ≤ k * w696289.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * w225675 (D.v565840.v892529 (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt w696289.w237649 ≤ g.β * sc.T ^ 3 ∧
    w522369 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  classical
  obtain ⟨⟨-, hW⟩, -⟩ := w080981
  have w874779 : sc.T ^ c ≤ g.β := hW.2.2.1
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have w404670 : (0 : ℝ) < sc.T := by linarith only [hT]
  have w646218 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 (by omega)) w874779
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w646218
  have w814361 : 0 < g.β := by linarith only [w195375]
  have w973029 : 1 ≤ sc.T ^ 60 := one_le_pow₀ w857782
  have w677425 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have w882635 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have w077616 : (k : ℝ) ≤ sc.T ^ 61 := by
    have w352159 : sc.T ^ 61 = sc.T * sc.T ^ 60 := by ring
    nlinarith only [w677425, w352159, hT, w973029]
  have w532320 : (1 : ℝ) ≤ k := w973029.trans w882635
  have w779677 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), w178017.v462080]
  have hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, w779677, Nat.cast_mul, mul_comm]
    exact w696289.card
  obtain ⟨w018434, -⟩ := w765895.w889719 (card := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (k := k)
    hT w646218 w077616 hcard (by positivity) le_rfl
  obtain ⟨w957052, w184633, w815141⟩ := w057671 hI
  have w539097 := w498027 hI
  have w374197 : w696289.w237649 = w808611 sc.n w696289.b := rfl
  have w731726 : w696289.D₁ = w217650 sc.n (w696289.b (none, w696289.τ)) (w696289.b (some (.inr w696289.j), w696289.τ)) := rfl
  rw [w374197, w731726]
  have w354181 : 0 ≤ w400455 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold w400455 w176568
    positivity
  have w032394 : 100 * (k : ℝ) ^ 2 * (g.β * (sc.T ^ 190)⁻¹ + 3) * (g.β * sc.T ^ 2) * sc.T +
      10 * (g.β * sc.T ^ 2) ^ 2 * sc.T + 1 ≤
      w522369 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold w522369
    linarith only [w354181]
  set E := w522369 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k with hE
  set w237649 := w808611 sc.n w696289.b with w078387
  set D₁ := w217650 sc.n (w696289.b (none, w696289.τ)) (w696289.b (some (.inr w696289.j), w696289.τ)) with w923271
  set e₁ := g.β * (sc.T ^ 190)⁻¹ with w033762
  set w139207 := g.β * sc.T ^ 2 with w177057
  set s := √w237649 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = w237649 := Real.sq_sqrt w957052
  have w446405 : 0 ≤ e₁ := by positivity
  have w611097 : 1 ≤ sc.T ^ 190 := one_le_pow₀ w857782
  have w383648 : e₁ ≤ g.β := by
    rw [w033762]
    calc g.β * (sc.T ^ 190)⁻¹ ≤ g.β * 1 := by gcongr; exact inv_le_one_of_one_le₀ w611097
      _ = g.β := mul_one _
  have w944431 : 1 ≤ sc.T ^ 2 := one_le_pow₀ w857782
  have w354103 : 0 ≤ w139207 := by positivity
  have w232179 : e₁ ≤ w139207 := by
    rw [w177057]; nlinarith only [w383648, w944431, w814361]
  have w340468 : 1 ≤ w139207 * sc.T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w195375 w944431) w857782
  have w053627 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have w058584 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [w532320]
  have w393578 : 0 ≤ (k : ℝ) ^ 2 * w139207 * sc.T := by positivity
  have w413642 : (s + e₁) ^ 2 ≤ w237649 + 3 * w139207 * sc.T * e₁ := by
    have h3 : s * e₁ ≤ w139207 * sc.T * e₁ := mul_le_mul_of_nonneg_right w184633 w446405
    have h4 : e₁ * e₁ ≤ w139207 * e₁ := mul_le_mul_of_nonneg_right w232179 w446405
    have h5 : w139207 * e₁ * 1 ≤ w139207 * e₁ * sc.T := mul_le_mul_of_nonneg_left w857782 (mul_nonneg w354103 w446405)
    nlinarith only [hsq, h3, h4, h5]
  have w809222 : (k : ℝ) ^ 2 * (3 * w139207 * sc.T * e₁) ≤ E := by
    have h1 : (k : ℝ) ^ 2 * (3 * w139207 * sc.T * e₁) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * sc.T := by
      nlinarith only [w393578, w446405]
    have h2 : 0 ≤ 10 * w139207 ^ 2 * sc.T + 1 := by positivity
    linarith only [h1, h2, w032394]
  have w076856 : 0 ≤ E := by
    have h1 : 0 ≤ (k : ℝ) ^ 2 * (3 * w139207 * sc.T * e₁) := by positivity
    linarith only [h1, w809222]
  have w525367 : E ≤ g.β ^ 2 * sc.T ^ 30 := w018434
  have hz2 : ∀ v, w225675 (D.z v) ^ 2 ≤ (s + e₁) ^ 2 := fun v =>
    pow_le_pow_left₀ (w603083 _) (w815141 v) 2
  have w375690 := w027771 D (ζ := s + e₁) w815141 (p := (0, 1)) (by simp)
  have w870743 : 0 ≤ D.v565840.v201174 := D.v565840.w609642
  have w079473 : (k : ℝ) ^ 2 * (s + e₁) ^ 2 ≤ (k : ℝ) ^ 2 * w237649 + E := by
    have := mul_le_mul_of_nonneg_left w413642 w053627
    linarith only [this, w809222]
  have w767044 := w603083 (D.v565840.v892529 (0, 1))
  have w685672 : 0 ≤ (k : ℝ) * (s + e₁) := by positivity
  have w003360 : w225675 (D.v565840.v892529 (0, 1)) ≤ (k : ℝ) * (s + e₁) := by
    by_contra hc
    push_neg at hc
    have h1 := mul_self_lt_mul_self w685672 hc
    nlinarith only [h1, w375690, w870743]
  have w480442 : 3 * w225675 (D.v565840.v892529 (0, 1)) ≤ E := by
    have w876289 : (k : ℝ) * (s + e₁) ≤ (k : ℝ) * (w139207 * sc.T + e₁) := by
      have : s + e₁ ≤ w139207 * sc.T + e₁ := by linarith only [w184633]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : 3 * ((k : ℝ) * (w139207 * sc.T)) ≤ 300 * ((k : ℝ) ^ 2 * w139207 * sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right w058584 (by positivity : (0 : ℝ) ≤ w139207 * sc.T), w393578]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * w139207 * sc.T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right w058584 w446405
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (w139207 * sc.T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, w340468]
      nlinarith only [h3, h4, w446405, w393578]
    have w911673 : 100 * ((k : ℝ) ^ 2 * w139207 * sc.T) * e₁ + 300 * ((k : ℝ) ^ 2 * w139207 * sc.T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * sc.T := by ring
    have h7 : 0 ≤ 10 * w139207 ^ 2 * sc.T + 1 := by positivity
    nlinarith only [w003360, w876289, h1, h2, w911673, h7, w032394]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hz2 v) w053627
    linarith only [this, w079473, w525367]
  · linarith only [w539097, w525367]
  · linarith only [w375690, w079473, w539097, w525367, w076856]
  · linarith only [w480442, w525367]
  · have : w139207 * sc.T = g.β * sc.T ^ 3 := by rw [w177057]; ring
    linarith only [w184633, this]
  · exact w525367

end w883580.Field.v690086.w429198
