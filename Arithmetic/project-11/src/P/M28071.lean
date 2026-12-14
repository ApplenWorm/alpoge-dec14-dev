import P.M82765
import P.M81874
import P.M93626
import P.M68901

section

noncomputable section

namespace w403962.w693281

open NumberField

private theorem w316282 (F : Type) [Field F] [NumberField F] : 0 ≤ w439130.v896959.w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold w439130.v896959.w627752
  linarith [Real.log_nonneg h]

private theorem w362924 (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ w153122 d := by
  unfold w153122
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem w250244 (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ w153122 d := by
  unfold w153122
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

theorem w447804 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      w200268 F d θ f Δ co := by
  obtain ⟨θ, w795580, hθ⟩ := w161535 F d hd
  obtain ⟨f, w295639, hfd, w432456, hind, hf⟩ := w234477 F d θ hd w795580 hθ
  obtain ⟨Δ, hΔ, w358853, w714124, w721131⟩ :=
    w625975 F d θ f hd w295639 hfd w432456 hind hθ
  choose c hc using w721131
  have w081924 (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := w316282 F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c w081924,
    { finrank_eq := hd
      monic := w295639
      natDegree_eq := hfd
      aeval_eq_zero := w432456
      linearIndependent := hind
      w632665 := w358853
      ne_zero := hΔ
      w977616 := w714124.trans <|
        mul_le_mul_of_nonneg_right (w362924 d) hL
      w622058 := hf
      w231143 := hθ.trans <|
        mul_le_mul_of_nonneg_right (w250244 d) hL
      w026292 := hc
      w430114 := fun x a =>
        w430114 F d θ f Δ hd w295639 hfd w432456 hind hθ hΔ w714124 x (c x) (hc x) a }⟩

end w403962.w693281
