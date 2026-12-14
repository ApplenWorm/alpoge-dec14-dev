import P.M87685

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273 w175273.S w175273.w205455 w175273.w129794 w175273.w892357 MvPolynomial
open w228282 (w833695 v708981)
open w581521.w964983 (v376252 v930430)
variable {n : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {χ χ' : w295602 n ℚ} {φ φ' : w295602 n ℂ → ℂ} {Γ : Subgroup (w473129 n)}

variable (a : w481439) (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D) {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
include a w109143 h₀
theorem w676138 {q s M Λ} (w962180 : w761908 e q s) (lw : Lw e M Λ Γ) (m : ℕ) (h : w132257 D μ₀ χ φ)
    (law : ∀ β ∈ w228282.w457624 g r M, ∀ δ ∈ Λ, w228282.w419489 β ∧ w581521.w323984 B.D.L B.D.y₀ δ ∧ ∀ μ, ∀ μ' ∈ v202846 D μ₀, e.σ μ = v481252 β δ (e.σ μ') →
      φ μ = ((w810138.den β.1 (e.σ μ').1).det * B.D.w825404 (v930430 B.D δ) (e.σ μ').2 ^ q) ^ m * φ μ')
    (w236842 : ∀ A : ℝ, ∃ C : ℝ, ∀ μ ∈ v202846 D μ₀, (∀ i j, |(w833695 (e.σ μ).1 i j).im| ≤ A) →
      ‖φ μ‖ ^ 2 * (w492105 (e.σ μ).1 * v376252 B.D (e.σ μ).2 ^ q) ^ m ≤ C) (w603763 : ∀ μ ∈ v202846 D μ₀, 0 < w492105 (e.σ μ).1 * v376252 B.D (e.σ μ).2 ^ q) :
    ∃ f, w232148 D μ₀ Γ (q * m) χ f ∧ ∀ μ F, w012146 D μ₀ μ F → f F = φ μ / w743629 s (of F) ^ m := by
  obtain ⟨f, p⟩ := h.ho
  have w136914 : ∀ {b}, w323984 D μ₀ b → ∀ μ, μ = v708981 b *ᵥ v708981 b⁻¹ *ᵥ μ := fun h μ => by rw [mulVec_mulVec, (w171211 h).2, one_mulVec]
  refine ⟨fun F => f F / w743629 s F ^ m, ⟨fun F ⟨μ, c⟩ => ((p μ F c).1.fun_div ((w627413 s F).fun_pow m)
    (pow_ne_zero m (w962180.ne μ F c))).analyticWithinAt, fun μ F c u d => ?_, fun γ hγ μ F c => ?_, fun t b μ F c => ?_, fun μ F c => ?_⟩,
    fun μ F c => congrArg (· / w743629 s (of F) ^ m) (p μ F c).2⟩
  · change f (of F * u :) / w743629 s (of F * u) ^ m * _ = f F / w743629 s (of F) ^ m
    rw [w962180.wt, (p μ F c).2, (p μ (of F * u :) ⟨c.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans c.2.2⟩).2, mul_pow,
      ← pow_mul, div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ (pow_ne_zero _ d)]
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, c.2.1, Matrix.neg_mul]
  · obtain ⟨b, β, hβ, δ, hδ, ha, hr⟩ := lw γ hγ
    obtain ⟨w530770, ia, l⟩ := law β hβ δ hδ
    have c' := v099498 (w171211 b) c (w448328 w109143 h₀ ⟨_, b⟩ c.1)
    have k := w136914 b μ
    generalize v708981 (γ.1.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ μ = μ' at c' k
    rw [show v708981 (γ.1.map (Int.cast : ℤ → ℝ)) = γ.1.map Int.cast from Matrix.ext fun _ _ => ofReal_intCast _] at c' k
    obtain ⟨y, z⟩ := w962180.law μ F c γ β δ w530770 ia ha hr μ' c'.1 k
    have n0 := w962180.ne μ F c
    change f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :) / w743629 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) ^ m = f F / w743629 s (of F) ^ m
    rw [mul_assoc] at z
    rw [(p _ _ c').2, (p μ F c).2, l μ μ' c'.1 y, ← z, mul_pow (w743629 _ _), mul_comm (_ ^ m) (φ μ'),
      mul_div_mul_right _ _ (pow_ne_zero m (right_ne_zero_of_mul (z ▸ n0)))]
  · change f ((1 + ad D.L ℂ t)ᵀ * of F :) / w743629 s ((1 + ad D.L ℂ t)ᵀ * of F) ^ m = _ * (f F / w743629 s (of F) ^ m)
    rw [w962180.idx μ F c t b, (p μ F c).2, ← mul_div_assoc, ← h.w899098 t b μ c.1,
      (p _ _ (v099498 (w304552 b) c (((w109143 n D μ₀ h₀).2.1 μ c.1).1 _ ((G D ℂ 2).neg_mem b)))).2]
  · obtain ⟨C, b⟩ := w236842 (∑ i, ∑ j, |(w833695 (e.σ μ).1 i j).im|)
    refine ⟨1 + C / (‖w743629 s (of F)‖ ^ 2 * (w492105 (e.σ μ).1 * v376252 B.D (e.σ μ).2 ^ q)) ^ m, fun t ht => ?_⟩
    have c' := v099498 (w171211 ht) c (w448328 w109143 h₀ ⟨_, ht⟩ c.1)
    replace b := b _ c'.1 fun i j => (congrArg _ (congrFun (congrFun (w963695 e a.G.f.w079153 a.l.w057649 a.l.w751528
      ((w109143 n D μ₀ h₀).1 _ _ ht ht).2 c.1) i) j)).trans_le (w701199 (fun i j => abs_nonneg (w833695 (e.σ μ).1 i j).im) i j)
    have n0 := norm_pos_iff.2 (w962180.ne _ _ c')
    have p0 := w603763 _ c'.1
    rw [← w962180.nm μ F c t ht _ c'.1 (w136914 ht μ)]
    refine w955569 ?_
    change ‖f ((t.map ofReal)ᵀ * of F :) / w743629 s ((t.map ofReal)ᵀ * of F) ^ m‖ ^ 2 ≤ _
    rw [show f ((t.map ofReal)ᵀ * of F :) = _ from (p _ _ c').2, norm_div, norm_pow, div_pow, mul_pow (_ ^ 2), pow_right_comm,
      ← mul_div_mul_right _ _ (pow_pos p0 m).ne']
    exact div_le_div_of_nonneg_right b (mul_pos (pow_pos (pow_pos n0 2) m) (pow_pos p0 m)).le
end w837530.v821721
