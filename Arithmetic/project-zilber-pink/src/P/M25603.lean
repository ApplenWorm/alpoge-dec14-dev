module
public import P.M34093
public import P.M44766
public import P.M53654
public import P.M52078
public import P.M35748
public import P.M02033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w737289 {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * Real.log (β * T ^ 61) ≤ 200 * Real.log (β * T) := by
  have w404670 : 0 < T := by linarith
  have w814361 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have w180663 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have w728164 : 39 * Real.log T ≤ Real.log β := by
    have := Real.log_le_log (by positivity) hβ
    rwa [Real.log_pow] at this
  rw [Real.log_mul w814361.ne' (by positivity), Real.log_mul w814361.ne' w404670.ne', Real.log_pow]
  push_cast
  linarith

theorem w993205 {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (w532320 : 0 ≤ k) (hk : k ≤ T) (w143865 : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have w404670 : 0 < T := by linarith
  have w999132 : k * n ≤ T * T := mul_le_mul hk hn w143865 w404670.le
  have h1 : k * (n * (β * (T ^ 50)⁻¹)) ≤ T * T * (β * (T ^ 50)⁻¹) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w999132 (by positivity)
  refine h1.trans ?_
  have w212397 : 2 ≤ T ^ 47 := by
    have : (100 : ℝ) ≤ T ^ 47 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  rw [div_eq_mul_inv, show T * T * (β * (T ^ 50)⁻¹) = β * (T * T * (T ^ 50)⁻¹) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [show T ^ 50 = T * T * (T * T ^ 47) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact inv_anti₀ (by positivity) (by nlinarith)

open Classical in
theorem w097167 (hH : w416668 L) : ∃ w168776 : ℕ, 10 ≤ w168776 ∧ ∀ c₂ : ℕ, w168776 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504; ∀ p (hp : p ∈ Ps),
      w741691 w J X V U.lv.w421579 s p ≤ w030227 sc g iA Θ s p := by
  obtain ⟨a₁, ha₁, h₁⟩ := w269596 hH
  obtain ⟨a₂, -, h₂⟩ := w213158 hH
  obtain ⟨a₃, -, h₃⟩ := w270111 hH
  refine ⟨max a₁ (max a₂ a₃), ha₁.trans (le_max_left _ _), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ ((le_max_left _ _).trans hc₂) cF hcF
  obtain ⟨b₂, hb₂⟩ := h₂ c₂ (((le_max_left _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  obtain ⟨b₃, w877967⟩ := h₃ c₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  refine ⟨max 39 (max b₁ (max b₂ b₃)), ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp U
  have w299506 : 39 ≤ c := (le_max_left _ _).trans hc
  have w234785 : b₁ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have w129776 : b₂ ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have w526886 : b₃ ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  by_cases hσ : σ = 1
  · exact hb₁ c w234785 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp hσ U
  intro p hp
  have e1 := w252759.w781229 hyp U p hp
  have e2 := hb₂ c w129776 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp hσ U p hp
  have w694113 := w877967 c w526886 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp hσ U p hp
  have hT := sc.w487912
  have w971392 : sc.T ^ c ≤ g.β := hyp.w654594.1.2.2.2.1
  have w333015 : sc.T ^ 39 ≤ g.β := le_trans (pow_le_pow_right₀ (by linarith) w299506) w971392
  have w814361 : 0 ≤ g.β := g.w751549.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have w463900 := w737289 hT w333015
  have w143865 : (0 : ℝ) ≤ sc.n := by positivity
  have w032394 := w993205 hT w814361 (by positivity) hyp.card w143865 sc.w971371
  have hD : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * w484201 g (iA α) / (w147085 p : ℝ)) +
      g.β * (sc.T ^ 50)⁻¹) ≤
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) +
        g.β / (2 * sc.T) := by
    have hsplit : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * w484201 g (iA α) / (w147085 p : ℝ)) +
        g.β * (sc.T ^ 50)⁻¹) = ∑ α, (16 * 5 * Real.log (g.β * sc.T ^ 61)) *
          (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
        (Fintype.card κ : ℝ) * (sc.n * (g.β * (sc.T ^ 50)⁻¹)) := by
      rw [← smul_eq_mul (Fintype.card κ : ℝ), ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [w484201, w147085]
      ring
    rw [hsplit]
    refine add_le_add (Finset.sum_le_sum fun α _ => ?_) w032394
    rw [show 200 * (sc.n : ℝ) * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) =
      (200 * Real.log (g.β * sc.T)) * (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right w463900 (by positivity)
  have hR : w030227 sc g iA Θ s p = ∑ α, s α p * (Real.log (w147085 p : ℝ) + 3 * g.η) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) + g.β / sc.T := by
    simp only [w030227, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [w147085]
    ring
  have w404670 : 0 < sc.T := by linarith
  have hq : g.β / (4 * sc.T) + g.β / (2 * sc.T) ≤ g.β / sc.T := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) w404670]
    nlinarith [mul_pos w404670 w404670]
  rw [hR]
  linarith

theorem w418585 (hH : w416668 L) : w782170 L := by
  obtain ⟨c₂, hc₂, hcap⟩ := w097167 hH
  obtain ⟨cF, hcF, w181343⟩ := w125904 hH c₂ hc₂
  obtain ⟨c₁, hc₁⟩ := hcap c₂ le_rfl cF hcF
  obtain ⟨c₃, hc₃⟩ := w181343 cF le_rfl
  refine ⟨max c₁ c₃, ?_⟩
  intro w sc g w080981 w985724 σ κ _ _ hcard iA w563421 w927450 S w402477 w535351 hbelow q _ w910240 J Θ _ _ _ w962453 X V hunif Ps
    hprimes s w773216
  have hyp : w572497 w (max c₁ c₃) sc g σ iA w563421 S q X V Ps s :=
    ⟨w080981, w985724, hcard, w927450, w402477, w535351, hbelow, w910240, w962453, hunif, hprimes, w773216⟩
  obtain ⟨U⟩ := hc₃ (max c₁ c₃) (le_max_right _ _) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp
  have htop := hc₁ (max c₁ c₃) (le_max_left _ _) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U
  exact ⟨U.lv.w223361, U.lv.w748434, U.lv.w493604, U.lv.Z, U.lv.w421579, U.lv.w405995, U.lv.w252960, U.lv.fix, U.lv.w847700, U.lv.approx,
    fun p hp => htop p hp⟩

end w883580.Field.v690086.w993584
