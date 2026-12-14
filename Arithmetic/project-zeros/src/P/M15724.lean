module

public import P.M53687
public import P.M54296
public import P.M92625
public import P.M99286
public import P.M47371
public import P.M55287
import P.M64312

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w052011

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w328674 {k K a ε σ' T e₀ M Θ c w733626 w824006 δ₁ sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (w404379 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (w888522 : 0 ≤ M * Θ ^ 2) (w905498 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (w432260 : D ≤ T) (hnx : w733626 ≤ a + ε) (hδ : δ₁ = 1 + D * σ' * ε)
    (w484146 : w824006 ≤ K * δ₁ + 3 * k * σ' * T) :
    w733626 * (K * (δ₁ + 4) + 10 * K) + a * (K * (e₀ + 2)) + (w824006 + (K * (δ₁ + 4) + 10 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  subst hδ
  have w532320 : 0 ≤ k := by linarith
  have w732630 : 0 ≤ σ' := by linarith
  have w404670 : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have hW : 0 ≤ K * (1 + D * σ' * ε + 4) + 10 * K := by positivity
  have w085608 : w733626 * (K * (1 + D * σ' * ε + 4) + 10 * K) ≤ (a + ε) * (K * (1 + D * σ' * ε + 4) + 10 * K) :=
    mul_le_mul_of_nonneg_right hnx hW
  have g1 : K * D * a ≤ 2 * k * T * T :=
    mul_le_mul (mul_le_mul hK2 w432260 hD0 (by positivity)) w404379 ha0 (by positivity)
  have f1 : K * D * a * (σ' * ε) ≤ 2 * k * T * T * (σ' * ε) := mul_le_mul_of_nonneg_right g1 (by positivity)
  have g2 : K * D ≤ 2 * k * T := mul_le_mul hK2 w432260 hD0 (by positivity)
  have w972280 : K * D * (σ' * ε) ≤ 2 * k * T * (σ' * ε) := mul_le_mul_of_nonneg_right g2 (by positivity)
  have f2 : K * D * (σ' * ε) * ε ≤ K * D * (σ' * ε) :=
    mul_le_of_le_one_right (by positivity) w316566
  have w207706 : K * ε ≤ 2 * k * σ' * ε := by
    have := mul_le_mul hK2 hσ (by norm_num) (by positivity)
    nlinarith
  have w816711 : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have w337210 : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have w182488 : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 w532320
  have w544219 : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have w075745 : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have w769193 : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have w287759 : k * σ' * ε * (9 * T + 62) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have w554925 : w824006 * ε ≤ (K * (1 + D * σ' * ε) + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right w484146 hε0
  have w885901 : K * D * (σ' * ε) * ε ≤ 2 * k * T * (σ' * ε) := f2.trans w972280
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg w532320 w888522
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  linarith [w085608, f1, w207706, w816711, w337210, w182488, w544219, w075745, w769193, w287759, w554925, w885901]

theorem w893925 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (y : w889322 w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ} {o : ℝ}
    (hy : v477383.w790130 y ((R : ℝ) / t) o) (X : w131897 → Γ) (hX : w369767 X) :
    dist (t • y.Y X) (w904492.w381057 R (t • y.Y X)) ≤ 2 * (t * o) + 1 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have w846707 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have w592256 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : w032032 (t • u) (R : ℝ) := by
    have := w703644.w950193 hu w846707
    rwa [mul_div_cancel₀ _ w592256.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ t * o := by
    rw [w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hd w592256.le
  have h1 := w703644.w344604 (x := t • y.Y X) hu'
  have h2 := w703644.w785821 R (t • y.Y X)
  linarith

theorem w662805 {w : w883580.w178017} {Γ₁ Γ₂ : Type} {X₁ : w131897 → Γ₁} {X₂ : w131897 → Γ₂} (h1 : Loc X₁) (h2 : Loc X₂)
    {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : w225675 (w851296 w.A.tow058570 X₁) ≤ T)
    (hn2 : w225675 (w851296 w.A.tow058570 X₂) ≤ T) (t : ℝ≥0) {R : ℕ}
    (hR : (t : ℝ) * (2 * (20 * T * (1 + Real.log (T / δ)))) ≤ R) :
    dist (w904492.w381057 R (t • w851296 w.A.tow058570 X₁ ⊞₂ t • w851296 w.A.tow058570 X₂))
      (t • w851296 w.A.tow058570 X₁ ⊞₂ t • w851296 w.A.tow058570 X₂) ≤ 4 * t * δ + 1 := by
  have w119855 : H X₁ ≤ T ^ 2 := by
    rw [← w761826 (W := w.A.tow058570) h1]
    exact pow_le_pow_left₀ (w603083 _) hn1 2
  have w775326 : H X₂ ≤ T ^ 2 := by
    rw [← w761826 (W := w.A.tow058570) h2]
    exact pow_le_pow_left₀ (w603083 _) hn2 2
  obtain ⟨y₁, hy₁, hd₁, -⟩ := w254753 w.w727006 h1 hT hδ hδ1 w119855
  obtain ⟨y₂, hy₂, hd₂, -⟩ := w254753 w.w727006 h2 hT hδ hδ1 w775326
  set x := t • w851296 w.A.tow058570 X₁ ⊞₂ t • w851296 w.A.tow058570 X₂ with hx
  have w846707 : (0 : ℝ) ≤ t := t.2
  have hu : w032032 (t • y₁ ⊞₂ t • y₂) ((R : ℕ) : ℝ) :=
    ((hy₁.range.smul t).box (hy₂.range.smul t)).mono (by linarith)
  have hd : dist x (t • y₁ ⊞₂ t • y₂) ≤ 2 * t * δ := by
    have e := w903466.w933315 (t • w851296 w.A.tow058570 X₁) (t • w851296 w.A.tow058570 X₂) (t • y₁) (t • y₂)
    rw [w903466.v039638, w903466.v039638, dist_comm (w851296 w.A.tow058570 X₁), dist_comm (w851296 w.A.tow058570 X₂)] at e
    have e1 := mul_le_mul_of_nonneg_left hd₁ w846707
    have e2 := mul_le_mul_of_nonneg_left hd₂ w846707
    linarith
  have h3 := w703644.w344604 (x := x) hu
  have h4 := w703644.w785821 R x
  rw [dist_comm]
  linarith

theorem w388231 {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)] {T : ℝ}
    (hT : 0 ≤ T) (hM : (Fintype.card σ : ℝ) ≤ T) (hN : ∀ α, Real.log (N α) ≤ T / 100) :
    Real.log (Fintype.card (Box N)) ≤ T ^ 2 := by
  have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
    simp only [w502244.Box, Fintype.card_pi, ZMod.card]
    push_cast
    rfl
  rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (T / 100) := by
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hN α
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  nlinarith

end w920300.v307400.w052011
