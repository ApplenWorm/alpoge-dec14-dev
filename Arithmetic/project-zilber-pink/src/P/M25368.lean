import P.M54183
import P.M67993
import P.M90307

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w581521.L
open Matrix Complex Finset
variable {n : ℕ} {L : w148367 n} {y u v w : Fin n → ℝ}

theorem w375538 (e : ad L ℝ u *ᵥ v = w) : ad L ℂ (v337716 u) * ad L ℂ (v337716 v) - ad L ℂ (v337716 v) * ad L ℂ (v337716 u) = ad L ℂ (v337716 w) := by
  rw [← w343292, ← e, w801708, w108612 u]
theorem w172829 (e : ad L ℝ u *ᵥ v = -w) : ad L ℂ (v337716 u) * ad L ℂ (v337716 v) - ad L ℂ (v337716 v) * ad L ℂ (v337716 u) = -ad L ℂ (v337716 w) := by
  rw [w375538 e, ← w846479]; exact congrArg _ (funext fun _ => ofReal_neg _)
theorem w861150 (e : ad L ℝ u *ᵥ v = 0) : Commute (ad L ℂ (v337716 u)) (ad L ℂ (v337716 v)) := sub_eq_zero.1 ((w375538 e).trans w611040)
theorem w863572 (h : y ∈ w715738 L) (a b : Fin n → ℂ) : (ad L ℂ a * (ad L ℂ a * ad L ℂ b)).trace = 0 := by
  have i := (w084195 (R := ℂ) h).isUnit
  have e : (ad L ℂ a * (ad L ℂ a * ad L ℂ b))ᵀ * w825663 L ℂ = -(w825663 L ℂ * (ad L ℂ b * ad L ℂ a * ad L ℂ a)) := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad L ℂ b)ᵀ * (ad L ℂ a)ᵀ * w650301 a - (ad L ℂ b)ᵀ * w650301 a * ad L ℂ a +
      w650301 b * ad L ℂ a * ad L ℂ a
  have := congrArg (fun M => (M * (w825663 L ℂ)⁻¹).trace) e
  simp only [mul_nonsing_inv_cancel_right _ _ i, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm _ (w825663 L ℂ)⁻¹, nonsing_inv_mul_cancel_left _ _ i, mul_assoc, trace_mul_comm (ad L ℂ b), mul_assoc] at this
  exact CharZero.eq_neg_self_iff.1 this
theorem w591258 {X Y K : Matrix (Fin n) (Fin n) ℂ} (e : Yᴴ * K = -(K * X)) : (w651116 Y)ᴴ * K = K * w651116 (-X) := by
  simp only [w651116, pow_two, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, star_inv₀, star_ofNat]
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) e + (2 : ℂ)⁻¹ • (Yᴴ * e - e * X)
theorem w139780 (u : Fin n → ℝ) : (ad L ℂ (v337716 u))ᴴ * w825663 L ℂ = -(w825663 L ℂ * ad L ℂ (v337716 u)) := by
  rw [← w003932, w108612]
  exact congrArg (· * _) (Matrix.ext fun _ _ => conj_ofReal _)

theorem w885815 : Lie.w876214 := by
  rintro n L y h b - s t c ⟨f1, f2, w207706, -⟩ B hB
  simp only [Lie.w059037] at w207706
  have w403562 : ∀ a, ad L ℝ y *ᵥ ad L ℝ y *ᵥ c a = -c a := fun a => w936305.1 (w763981.1 (f2 a).2.2.1)
  have w391106 : ∀ a b, a ≠ b → ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    rw [w605519 y, mulVec_neg, (w207706 a b d).2, neg_zero]
  have w367541 : ∀ a b, a ≠ b → ad L ℝ (ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    have := v511422 (L := L) y (c a) (ad L ℝ y *ᵥ c b)
    rwa [w391106 a b d, w403562, mulVec_neg, (w207706 a b d).1, mulVec_zero, neg_zero, add_zero, eq_comm] at this
  have w484959 : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ c a = -(ad L ℝ y *ᵥ c a) := fun a => by
    rw [w605519, w605519 y, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f2 a).2.2.2]
  have w766485 : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c a = c a := fun a => by
    rw [v511422, w484959, w605519 _ y, v511422 y (c a), w567354, mulVec_neg, w403562, mulVec_neg, w567354]
    simp [w611040]
  have tr : ∀ a, (ad L ℂ (v337716 y) * ad L ℂ (v337716 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace = (c a ⬝ᵥ w825663 L ℝ *ᵥ c a : ℝ) := fun a => by
    have w456038 := w519622 (L := L) (c a) y (ad L ℝ y *ᵥ c a)
    rw [w605519 (c a) y, neg_dotProduct, neg_inj, w519622, w403562, mulVec_neg, dotProduct_neg, neg_neg, w891079 y] at w456038
    rw [w456038]
    generalize ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a = k
    simp [w108612, trace, mul_apply]
  have g := (w174642.w942788.v376252 hB).isUnit
  obtain ⟨k, w456038, w475049⟩ := w879887 (H := v926915 L (v337716 y)) (X := fun a => ad L ℂ (v337716 (c a)) - I • ad L ℂ (v337716 (ad L ℝ y *ᵥ c a)))
    (Y := fun a => ad L ℂ (v337716 (c a)) + I • ad L ℂ (v337716 (ad L ℝ y *ᵥ c a)))
    (h := fun a => (2 * I) • ad L ℂ (v337716 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))) (w906345 h)
    ((w174642.w942788.w561160 hB).symm.trans (by rw [w804872, w456998, v926915, w108612, pow_two]; rfl))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ g])
    (fun a => w288319.2 (by
      rw [v926915]
      linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        I • w375538 (L := L) (u := y) (v := c a) rfl - (I * I) • w172829 (w403562 a) + I_mul_I • ad L ℂ (v337716 (c a))))
    (fun a => w288319.2 (by
      rw [v926915]
      linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        -(I • w375538 (L := L) (u := y) (v := c a) rfl) - (I * I) • w172829 (w403562 a) + I_mul_I • ad L ℂ (v337716 (c a))))
    (fun a => by
      constructor
      · linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • w375538 (L := L) (u := c a) (v := ad L ℝ y *ᵥ c a) rfl
      · linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • w172829 (w484959 a) + (2 * I * I) • w375538 (w766485 a) + (2 * I_mul_I) • ad L ℂ (v337716 (c a)))
    fun a b d => by
      have w087246 := w861150 (w207706 a b d).1
      have w105579 := (w861150 (w391106 a b d)).smul_right I
      have w358612 := (w861150 (w391106 b a d.symm)).symm.smul_left I
      have w862949 := ((w861150 (w367541 a b d)).smul_left I).smul_right I
      exact ⟨(w087246.sub_left w358612).sub_right (w105579.sub_left w862949), (w087246.add_left w358612).add_right (w105579.add_left w862949),
        (w087246.sub_left w358612).add_right (w105579.sub_left w862949)⟩
  have w303567 : ∀ a, c a ⬝ᵥ w825663 L ℝ *ᵥ c a = k a := fun a => ofReal_injective (by
    rw [ofReal_natCast, ← w456038, ← tr]
    simp only [w804872, v926915, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, trace_smul, trace_sub, w863572 h, smul_eq_mul]
    linear_combination (ad L ℂ (v337716 y) * ad L ℂ (v337716 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace * I_mul_I)
  have cs : ∀ f : Fin s → Fin n → ℝ, ∑ a, (t a : ℂ) • ad L ℂ (v337716 (f a)) = ad L ℂ (v337716 (∑ a, t a • f a)) := fun f => by
    simp only [← w758509, ← w963047]
    exact congrArg _ (funext fun i => by simp [v337716])
  replace w475049 := w475049 (fun a => t a) univ
  simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, smul_comm _ I, ← smul_sum, cs, ← mulVec_smul,
    ← mulVec_sum, ← f1] at w475049
  have e : Lie.w100606 L (Lie.w596062 L y b) = w651116 (ad L ℂ (v337716 b) + I • ad L ℂ (v337716 (ad L ℝ y *ᵥ b))) := by
    rw [← w758509, ← w512220]; rfl
  simp only [w303567, Real.rpow_natCast]
  push_cast
  rw [e, ← w475049, mul_comm, ← det_mul, conjTranspose_mul, Matrix.mul_assoc (of B)ᴴ (w651116 _)ᴴ,
    w591258 (X := ad L ℂ (v337716 b) - I • ad L ℂ (v337716 (ad L ℝ y *ᵥ b))) (by
      rw [conjTranspose_add, conjTranspose_smul, add_mul, smul_mul_assoc, w139780, w139780, mul_sub, mul_smul_comm, star_def, conj_I]
      module), Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹, mul_nonsing_inv_cancel_left _ _ g]
  simp only [Matrix.mul_assoc]

end w581521.L
