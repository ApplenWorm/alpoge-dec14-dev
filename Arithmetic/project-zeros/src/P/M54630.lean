module
public import P.M26065
public import P.M86618
public import P.M52190
public import P.M68876
public import P.M05460
public import P.M63565
public import P.M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

theorem w817537 (hTS : v193216.w103517) (w158879 : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →

      sc.ω.w953472 (Θ ^ (-(A : ℝ))) fun P =>
        w838105 (Θ ^ (-(A : ℝ))) (w142633 (w := w) sc.n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) P)
          (w967363 sc.n ϖ r 0 g f P) := by
  obtain ⟨w593578, hP⟩ := w577559.w619234 hTS w158879
  obtain ⟨w752463, hO⟩ := w701144.order hTS w158879
  refine ⟨max w593578 w752463, fun ce hce A => ?_⟩
  obtain ⟨A', w911444, w494166⟩ := hO ce ((le_max_right _ _).trans hce) A
  obtain ⟨C, w242070, hP'⟩ := hP ce ((le_max_left _ _).trans hce) A'
  refine ⟨C, max w242070 w911444, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn w156941 w715732 w731313 w981415 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ w813904).trans hG
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w487940 : ∀ c' : ℕ, c' ≤ max w242070 w911444 → w386538 c' sc g sc.T := fun c' hc => w386538.w635123 hW w857782 hc
  have mG : ∀ c' : ℕ, c' ≤ max w242070 w911444 → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc =>
    (pow_le_pow_right₀ w813904 hc).trans hG
  have w416511 : ∀ c' : ℕ, c' ≤ max w242070 w911444 → sc.G ^ c' ≤ sc.ω.Λ := fun c' hc =>
    (pow_le_pow_right₀ w417284 hc).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ max w242070 w911444 → Θ ^ c' ≤ sc.T := fun c' hc =>
    (pow_le_pow_right₀ w650868 hc).trans w731313
  have w895930 := hP' w sc g (w111917.mono (le_max_left _ _) hR) (w487940 _ (le_max_left _ _)) (mG _ (le_max_left _ _)) hT
    (w416511 _ (le_max_left _ _)) he Θ r k h1 hk hrn w156941 w715732 (mΘ _ (le_max_left _ _)) w981415 hβ hη ϖ i₀ hC hK hϖ f hf ht
  exact w494166 w sc g (w111917.mono (le_max_right _ _) hR) (w487940 _ (le_max_right _ _)) (mG _ (le_max_right _ _)) hT
    (w416511 _ (le_max_right _ _)) he Θ r k h1 hk hrn w156941 w715732 (mΘ _ (le_max_right _ _)) w981415 hβ hη ϖ i₀ hK hϖ f hf ht w895930

end w920300.v359527
