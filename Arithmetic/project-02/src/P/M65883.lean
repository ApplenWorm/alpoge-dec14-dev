import P.M05259
import P.M28784

namespace w439130.w705092.Cone

open Set

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma w221499 (hs : w742713) {U : w166840 X n} (hU : U.w169128)
    (hc : IsPreconnected U.Ω) {f g : X → ℂ} (hf : U.w750543 f) (hg : U.w750543 g)
    (w029106 : ∃ x ∈ U.Ω, f x ≠ 0) (hg0 : ∃ x ∈ U.Ω, g x ≠ 0) :
    ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, w759487, -⟩ := hs n X U hU
  obtain ⟨x, hx, hgx⟩ := hg0
  obtain ⟨V, hV, w833412⟩ := continuousOn_iff'.1 (hcont g hg) {0}ᶜ isOpen_compl_singleton
  have hxV : x ∈ V := ((w833412 ▸ (⟨hgx, hx⟩ : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω)) : x ∈ V ∩ U.Ω).1
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 ((w759487 hc f hf w029106).1 hx) V hV hxV
  have hyg : y ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := w833412 ▸ ⟨hyV, hy.1⟩
  exact ⟨y, hy.1, hy.2, hyg.1⟩

private lemma w772980 {U : w166840 X n} {f g : X → ℂ} (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 (f * g) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private lemma w947094 {U : w166840 X n} {f : X → ℂ} (hf : U.w750543 f) (m : ℕ) : U.w750543 (f ^ m) :=
  fun O σ h => (hf O σ h).pow m

theorem w923816 : w898422 := by
  intro G n e a b X _ U φ φ' B hU hφ hφ' hB hE
  obtain ⟨C₀, hC₀⟩ := hB
  set q : ℕ := (a + b + 1) * e + 1 with hq
  have w190203 : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, ⟨w934379, w916795, C₁, hC₁⟩, w229978⟩ := hφ (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, ⟨w049489, w297010, C₂, hC₂⟩, w026792⟩ := hφ' (1 / q) (by positivity)
  obtain ⟨k₃, hk₃, h₃, ⟨w799573, w551805, C₃, w512983⟩, w825047⟩ := hE
  set p₁ := a * k₂ * k₃ * q
  set p₂ := b * k₁ * k₃ * q
  set p₃ := k₁ * k₂ * (a + b + 1)
  have hp₃ : p₃ ≠ 0 := by positivity
  have hnz : ∀ {f : X → ℂ}, U.w750543 f → (∀ x ∉ U.Ω, f x = 0) → f ≠ 0 → ∃ x ∈ U.Ω, f x ≠ 0 := by
    intro f _ hoff w713276
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact w713276 (funext fun x => by by_cases hx : x ∈ U.Ω <;> simp [hcon, hoff, hx])
  have w621076 := hnz w934379 w916795 w229978
  have w914654 := hnz w049489 w297010 w026792
  have w128098 := hnz w799573 w551805 w825047
  have hc := hU.2.isPreconnected
  obtain ⟨x₁, hx₁, h₁x, h₂x⟩ := w221499 G.w727006.w793227 hU.1 hc w934379 w049489 w621076 w914654
  obtain ⟨x, hx, w442953, h₃x⟩ := w221499 G.w727006.w793227 hU.1 hc
    (w772980 (w947094 w934379 p₁) (w947094 w049489 p₂)) w799573
    ⟨x₁, hx₁, by simp [h₁x, h₂x]⟩ w128098
  refine ⟨k₁ * k₂ * k₃ * q, by positivity, h₁ ^ p₁ * h₂ ^ p₂ * h₃ ^ p₃,
    ⟨w772980 (w772980 (w947094 w934379 p₁) (w947094 w049489 p₂)) (w947094 w799573 p₃), fun y hy => ?_,
      max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃ * Real.exp (k₁ * k₂ * k₃ * C₀), fun y hy => ?_⟩,
    fun h0 => ?_⟩
  · simp [w551805 y hy, hp₃]
  · have hα : 0 ≤ U.α y := by
      unfold w166840.α w772194.w142498
      exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    have w349350 : 0 ≤ B y + C₀ := by simpa using hC₀ y hy
    have step : ∀ {C t : ℝ} {f : X → ℂ}, ‖f y‖ ^ 2 ≤ C * Real.exp t → ∀ m : ℕ,
        ‖f y ^ m‖ ^ 2 ≤ max C 0 ^ m * Real.exp (m * t) := by
      intro C t f hf m
      rw [norm_pow, ← pow_mul, pow_mul', Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) m
    have e₁ := step (hC₁ y hy) p₁
    have e₂ := step (hC₂ y hy) p₂
    have e₃ := step (w512983 y hy) p₃
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, mul_pow] at e₁ e₂ e₃ ⊢
    have key : (p₁ : ℝ) * ((k₁ : ℝ) • (φ + (1 / (q : ℝ)) • U.α)) y +
        (p₂ : ℝ) * ((k₂ : ℝ) • (φ' + (1 / (q : ℝ)) • U.α)) y + (p₃ : ℝ) * ((k₃ : ℝ) • ((e : ℝ) • B - U.α)) y ≤
          ↑k₁ * ↑k₂ * ↑k₃ * C₀ + (((k₁ * k₂ * k₃ * q : ℕ) : ℝ) • ((a : ℝ) • φ + (b : ℝ) • φ' + B)) y := by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [← sub_nonneg]
      have hd : ↑k₁ * ↑k₂ * ↑k₃ * C₀ + ↑(k₁ * k₂ * k₃ * q) * (↑a * φ y + ↑b * φ' y + B y) -
          (↑p₁ * (↑k₁ * (φ y + 1 / ↑q * U.α y)) + ↑p₂ * (↑k₂ * (φ' y + 1 / ↑q * U.α y)) +
            ↑p₃ * (↑k₃ * (↑e * B y - U.α y))) = ↑k₁ * ↑k₂ * ↑k₃ * ((B y + C₀) + U.α y) := by
        simp only [p₁, p₂, p₃, hq]
        push_cast
        field_simp
        ring
      rw [hd]
      positivity
    have w354342 := Real.exp_le_exp.2 key
    clear_value p₁ p₂ p₃ q
    rw [Real.exp_add, Real.exp_add, Real.exp_add] at w354342
    have hM := mul_le_mul_of_nonneg_left w354342
      (by positivity : (0 : ℝ) ≤ max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃)
    refine (mul_le_mul (mul_le_mul e₁ e₂ (by positivity) (by positivity)) e₃ (by positivity)
      (by positivity)).trans ?_
    linear_combination hM
  · have := congrFun h0 x
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this w442953
    exact mul_ne_zero w442953 (pow_ne_zero _ h₃x) this

end w439130.w705092.Cone
