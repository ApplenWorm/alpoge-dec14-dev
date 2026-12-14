module
public import P.M26065
public import P.M86618
public import P.M52190
public import P.M81134
public import P.M52634
public import P.M17259
public import P.M06942
public import P.M40280
public import P.M97479

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w577559
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

private theorem w480742 {sc : w816080} {Θ : ℝ} {c : ℕ} (A : ℕ) (hΘ : 1 ≤ Θ) (hc : 729 * (2 * A + 6) ≤ c)
    (w731313 : Θ ^ c ≤ sc.T) : w648824.v670591 sc 6 ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) := by
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have w423507 : 0 < Θ := by linarith
  have h1 : Θ ^ (729 * (2 * A + 6)) ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans w731313
  have h2 : Θ ^ ((2 * A + 6 : ℕ) : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
    have e : Θ ^ ((2 * A + 6 : ℕ) : ℝ) = (Θ ^ (729 * (2 * A + 6))) ^ ((1 / 3 : ℝ) ^ 6) := by
      rw [← Real.rpow_natCast Θ (729 * (2 * A + 6)), ← Real.rpow_mul w423507.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  unfold w648824.v670591
  rw [Real.rpow_neg w404670.le, Real.rpow_neg w423507.le]
  exact inv_anti₀ (by positivity) h2

private theorem w896061 {Θ G δ : ℝ} (A : ℕ) (hΘ : 100 ≤ Θ) (hG : G ≤ 72 * Θ ^ 4) (w522544 : 0 ≤ δ)
    (hδ : δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ))) : √(4 * δ * √G) ≤ Θ ^ (-(A : ℝ)) := by
  have w423507 : 0 < Θ := by linarith
  have hsG : √G ≤ 9 * Θ ^ 2 := by
    calc √G ≤ √((9 * Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg w423507.le 4])
      _ = 9 * Θ ^ 2 := Real.sqrt_sq (by positivity)
  have hu : Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) = (Θ ^ (-(A : ℝ))) ^ 2 * (Θ ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast (Θ ^ (-(A : ℝ))) 2, ← Real.rpow_mul w423507.le, ← Real.rpow_natCast Θ 6,
      ← Real.rpow_neg w423507.le, ← Real.rpow_add w423507]
    congr 1
    push_cast
    ring
  set u := Θ ^ (-(A : ℝ)) with w657862
  have hu0 : 0 < u := Real.rpow_pos_of_pos w423507 _
  have w472162 : δ ≤ u ^ 2 * (Θ ^ 6)⁻¹ := by rw [← hu]; exact hδ
  have key : 4 * δ * √G ≤ u ^ 2 := by
    have h1 : 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) :=
      mul_le_mul (by linarith) hsG (Real.sqrt_nonneg _) (by positivity)
    have w155282 : 10000 ≤ Θ ^ 2 := by nlinarith
    have w472762 : 36 ≤ Θ ^ 4 := by nlinarith
    have h2 : 36 * Θ ^ 2 ≤ Θ ^ 6 := by
      calc 36 * Θ ^ 2 ≤ Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_right w472762 (by positivity)
        _ = Θ ^ 6 := by ring
    have h3 : 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := by
      field_simp
      ring
    have h4 : (36 * Θ ^ 2) / Θ ^ 6 ≤ 1 := (div_le_one (by positivity)).2 h2
    calc 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) := h1
      _ = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := h3
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = u ^ 2 := mul_one _
  calc √(4 * δ * √G) ≤ √(u ^ 2) := Real.sqrt_le_sqrt key
    _ = u := Real.sqrt_sq hu0.le

theorem w619234 (hTS : v193216.w103517) (w158879 : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ,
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
          (fun E => w967363 sc.n ϖ (r - k) k g f P (w751062 k (r - k) E)) := by
  obtain ⟨c₁, h₁⟩ := w885768 hTS w158879
  obtain ⟨c₂, h₂⟩ := w736726
  refine ⟨max c₁ c₂, fun ce hce A => ?_⟩
  obtain ⟨C, c₃, h₃⟩ := h₁ ce ((le_max_left _ _).trans hce) (2 * A + 6)
  refine ⟨C, max (max c₃ c₂) (max 2 (729 * (2 * A + 6))), ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn w156941 w715732 w731313 w981415 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ w813904).trans hG
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have hc₃ : c₃ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_right _ _) (le_max_left _ _)
  have w009678 : 2 ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_right _ _)
  have w970366 : 729 * (2 * A + 6) ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have mG : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → (g.β * sc.T) ^ c' ≤ sc.G :=
    fun c' h => (pow_le_pow_right₀ w813904 h).trans hG
  have w416511 : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → sc.G ^ c' ≤ sc.ω.Λ :=
    fun c' h => (pow_le_pow_right₀ w417284 h).trans hΛ
  have mΘ : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ w650868 h).trans w731313
  have w566685 : ∀ c', c' ≤ max c₁ c₂ → w111917 c' sc g := fun c' h =>
    ⟨⟨le_trans hR.1.1 (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 h)), hR.1.2⟩, w386538.w635123 hR.2 w857782 h⟩
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by omega)) w731313
  obtain ⟨w075696, w845218, hP⟩ := w902350.w633906 w.w012600 w009678 hW w156941 w671688 w981415 hK hϖ hf ht
  generalize hm : r - k = m
  have w062960 : m + k = r := by omega
  obtain ⟨δ, kl, w522544, w699849, w869096⟩ : ∃ δ : ℝ, ∃ kl : ℕ, 0 ≤ δ ∧ δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) ∧
      sc.ω.w953472 δ fun P => w838105 δ (w967363 sc.n ϖ m k g f P)
        (w221593 (w := w) r m k sc.n g i₀ kl ⌈Real.log 2 / g.η⌉₊ P) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      obtain rfl : k = r := by omega
      exact ⟨w648824.v670591 sc 6, 0, Real.rpow_nonneg w404670.le _, w480742 A w650868 w970366 w731313,
        h₂ w sc g (w566685 c₂ (le_max_right _ _)) (mG c₂ hc₂) hT (w416511 c₂ hc₂) Θ _ h1 hrn w156941 w715732 (mΘ c₂ hc₂) w981415 hβ hη
          ϖ i₀ hK hϖ f hf ht i₀ 0 ⌈Real.log 2 / g.η⌉₊⟩
    · exact ⟨Θ ^ (-((2 * A + 6 : ℕ) : ℝ)), ⌈C * Real.log Θ / g.η⌉₊, Real.rpow_nonneg (by linarith) _, le_rfl,
        h₃ w sc g (w566685 c₁ (le_max_left _ _)) (w386538.w635123 hW w857782 hc₃) (mG c₃ hc₃) hT (w416511 c₃ hc₃) he Θ r m k hpos
          w062960 hrn w156941 w715732 (mΘ c₃ hc₃) w981415 hβ hη ϖ i₀ hC hK hϖ f hf ht⟩
  have w588240 : ∀ P ∈ sc.ω.S, w183652 (P : ℕ) sc.n (v795985.w313887 r m k (w710799 g f)) (v795985.w313887 r m k (w710799 g f)) ≤
      72 * Θ ^ 4 := by
    intro P w572634
    obtain ⟨-, hB, -⟩ := hP P w572634
    refine (w902350.w383441 hB w062960).trans ?_
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have e1 : ((r : ℝ) + 1) * sc.n ≤ (2 * Θ) * Θ := mul_le_mul (by linarith) w075696 w143865 (by linarith)
    have e2 : (6 * (r : ℝ)) ^ 2 ≤ (6 * Θ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((r : ℝ) + 1) * sc.n * (6 * r) ^ 2 ≤ (2 * Θ) * Θ * (6 * Θ) ^ 2 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 72 * Θ ^ 4 := by ring
  unfold v052466.w953472 at w869096 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P)
    (w869096.trans (w699849.trans (Real.rpow_le_rpow_of_exponent_le w650868 (by push_cast; linarith))))
  intro P w022361
  simp only [Finset.mem_filter] at w022361 ⊢
  refine ⟨w022361.1, fun hQ => w022361.2 ?_⟩
  obtain ⟨w518737, hB, w539582⟩ := hP P w022361.1
  have hA := w902350.w610402 (w := w) w062960 hrn (sc.ω.w899016 P w022361.1) w518737 sc.w098468 w845218 hB w539582 w522544 hQ
  exact fun E E' hu => (hA E E' hu).trans (w896061 A w715732 (w588240 P w022361.1) w522544 w699849)

end w920300.v359527.w577559
