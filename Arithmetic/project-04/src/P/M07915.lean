import Mathlib
import P.M49818
import P.M05344

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w485961

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E Height

noncomputable section

theorem w859318 (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) : ∑ w ∈ S, Real.log (Core.w034681 w b)⁻¹ ≤ Height.logHeight₁ b := by
  have h := w733392.G.w823403 F (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) b
  rw [Finset.sum_map] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) h
  simp [Core.w034681, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

theorem w679331 (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (b t : F)
    (T : ℕ) (hT : 1 ≤ T) (hb : b ≠ 0) (h : Core.w034681 w b ≤ Core.w034681 w t ^ T) :
    (T : ℝ) * Real.log (Core.w034681 w t)⁻¹ ≤ Real.log (Core.w034681 w b)⁻¹ := by
  have w055743 : 0 < Core.w034681 w b := AbsoluteValue.pos _ hb
  have w846707 : 0 < Core.w034681 w t := by
    by_contra hc
    have h0 : Core.w034681 w t = 0 := le_antisymm (not_lt.mp hc) (AbsoluteValue.nonneg _ _)
    rw [h0, zero_pow (by omega)] at h
    linarith
  rw [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
  exact Real.log_le_log w055743 h


theorem w519189 {F : Type} [Field F] (y q : Fin 5 → F) :
    Core.w291968 y q = w403893 (w178212 y q) ∘ finSuccEquiv 10 := by
  funext k
  fin_cases k <;> rfl

theorem w337338 (F : Type) [Field F] [NumberField F] (x ξ : Fin 10 → F)
    (L : Fin 10 → MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : 1 ≤ B) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hN : ∀ i, w061632 (L i) ≤ B) (hξ : ∀ i, ξ i = aeval x (L i)) :
    logHeight (w403893 ξ) ≤ logHeight (w403893 x) + (Module.finrank ℚ F : ℝ) * Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have w725764 : ∀ v : InfinitePlace F,
      (⨆ o, v (w403893 ξ o)) ≤ (B : ℝ) * ⨆ o, v (w403893 x o) := by
    intro v
    have hM := w771213.w813201 (fun z => v z) (map_one v) x
    refine w771213.w444789 (fun z => v z) (map_one v) ξ _
      (one_le_mul_of_one_le_of_one_le hB' hM) (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (w061632 (L i) : ℝ) * (⨆ o, v (w403893 x o)) ^ (L i).totalDegree :=
          w771213.w258997 v.val (fun z => (w771213.w241698 v z).le) x _ hM
            (fun i => w771213.w748006 (fun z => v z) x i) (L i)
      _ ≤ (B : ℝ) * (⨆ o, v (w403893 x o)) ^ 1 := by
          gcongr
          · exact_mod_cast hN i
          · exact hL i
      _ = _ := by rw [pow_one]
  have w353627 : ∀ v : FinitePlace F, (⨆ o, v (w403893 ξ o)) ≤ ⨆ o, v (w403893 x o) := by
    intro v
    have hM := w771213.w813201 (fun z => v z) (map_one v) x
    refine w771213.w444789 (fun z => v z) (map_one v) ξ _ hM (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (⨆ o, v (w403893 x o)) ^ (L i).totalDegree :=
          w771213.w309277 v.val (w771213.w884509 v) (fun z => w771213.w487885 v z) x _ hM
            (fun i => w771213.w748006 (fun z => v z) x i) (L i)
      _ ≤ (⨆ o, v (w403893 x o)) ^ 1 := pow_le_pow_right₀ hM (hL i)
      _ = _ := pow_one _
  have w633376 : (0 : ℝ) < B := by linarith
  have w137697 : mulHeight (w403893 ξ) ≤ (B : ℝ) ^ Module.finrank ℚ F * mulHeight (w403893 x) := by
    rw [NumberField.mulHeight_eq (w771213.w263940 ξ),
      NumberField.mulHeight_eq (w771213.w263940 x)]
    have hA : ∏ v : InfinitePlace F, (⨆ o, v (w403893 ξ o)) ^ v.mult ≤
        (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (w403893 x o)) ^ v.mult := by
      calc _ ≤ ∏ v : InfinitePlace F, ((B : ℝ) * ⨆ o, v (w403893 x o)) ^ v.mult := by
            apply Finset.prod_le_prod₀
            · intro v _
              exact pow_nonneg (zero_le_one.trans (w771213.w813201 (fun z => v z) (map_one v) ξ)) _
            · intro v _
              exact pow_le_pow_left₀
                (zero_le_one.trans (w771213.w813201 (fun z => v z) (map_one v) ξ)) (w725764 v) _
        _ = _ := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hF : ∏ᶠ v : FinitePlace F, (⨆ o, v (w403893 ξ o)) ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (w403893 x o)) :=
      w771213.w695240 (fun v => w771213.w813201 (fun z => v z) (map_one v) ξ)
        w353627 (w771213.w751122 x)
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (w403893 ξ o)) :=
      finprod_nonneg (fun v => zero_le_one.trans (w771213.w813201 (fun z => v z) (map_one v) ξ))
    have h1 : 0 ≤ (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (w403893 x o)) ^ v.mult :=
      mul_nonneg (pow_nonneg w633376.le _) (Finset.prod_nonneg fun v _ =>
        pow_nonneg (zero_le_one.trans (w771213.w813201 (fun z => v z) (map_one v) x)) _)
    calc _ ≤ _ := mul_le_mul hA hF h0 h1
      _ = _ := by ring
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (w403893 ξ))
      ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ F * mulHeight (w403893 x)) :=
        Real.log_le_log (mulHeight_pos _) w137697
    _ = _ := by
        rw [Real.log_mul (pow_pos w633376 _).ne' (mulHeight_pos _).ne', Real.log_pow]
        ring

theorem w907469 (P : MvPolynomial (Fin 10) ℤ) (h : P.IsHomogeneous 1) :
    P.totalDegree ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (h.totalDegree hP).le

theorem w983903 (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) ≤ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end

end w733392.X.w485961

namespace w733392.X

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E Height

theorem w659411 : w558764 := by
  intro F _ _ y q ξ δ lam mu hLP w605702 K w109557 T' w409063 S hK1 w750954 hD0 hT' w795580 w660189 w713276 hS
  have w372449 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have w857782 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have w644548 : w409063 ≠ 0 := by
    rintro rfl
    exact w713276 (by simp)
  have h1 : (T' : ℝ) * ∑ w ∈ S, Real.log (Core.w034681 w (q 0 - y 0))⁻¹ ≤
      Height.logHeight₁ (aeval ξ w409063) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun w hw => w485961.w679331 F w _ _ T' w857782 w713276 (hS w hw)).trans
      (w485961.w859318 F S _)
  have h2 := w733392.G.w045414 F (Fin 10) w409063 ξ
  have hnorm : Real.log (w061632 w409063) ≤ (v821188 δ : ℝ) := by
    have w860464 := w771213.w963675 w409063 w644548
    calc Real.log (w061632 w409063) ≤ Real.log ((2 ^ v821188 δ : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast w660189.2)
      _ ≤ _ := w485961.w983903 _
  have hξ : ∀ i, ξ i = aeval (w178212 y q) (mu i) := by
    intro i
    have h := congrArg (aeval ξ) (hLP.2.2.1 i)
    rw [aeval_X, aeval_bind₁] at h
    rw [show (fun j => aeval ξ (lam j)) = w178212 y q from funext w605702] at h
    exact h.symm
  have h3 := w485961.w337338 F (w178212 y q) ξ mu (2 ^ (δ ^ 2)) Nat.one_le_two_pow
    (fun i => w485961.w907469 _ (hLP.2.1 i).1) (fun i => (hLP.2.1 i).2) hξ
  have w573381 : Height.logHeight (Core.w291968 y q) = Height.logHeight (w403893 (w178212 y q)) := by
    rw [w485961.w519189, logHeight_comp_equiv]
  have hδ1 : 1 ≤ δ := le_trans hK1 w750954
  have w493937 : Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) ≤ (v821188 δ : ℝ) := by
    refine (w485961.w983903 _).trans ?_
    have : δ ^ 2 ≤ v821188 δ := by
      unfold v821188
      exact Nat.pow_le_pow_right hδ1 (by omega)
    exact_mod_cast this
  have w416328 := logHeight_nonneg (w403893 ξ)
  have w842912 : (w409063.totalDegree : ℝ) ≤ w109557 := by exact_mod_cast w795580
  set w648101 := ∑ w ∈ S, Real.log (Core.w034681 w (q 0 - y 0))⁻¹ with hI0
  set H := Height.logHeight (Core.w291968 y q) with hH
  set d := (Module.finrank ℚ F : ℝ) with hd
  set w052507 := (v821188 δ : ℝ) with hΘ
  set hx := logHeight (w403893 ξ) with hhx
  set w084172 := Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) with w836084
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have w378662 : (1 : ℝ) ≤ w109557 := by exact_mod_cast hD0
  have w363435 : (T' : ℝ) = K * w109557 := by rw [hT']; push_cast; ring
  have w423507 : 0 ≤ w052507 := Nat.cast_nonneg _
  have e1 : (w409063.totalDegree : ℝ) * hx ≤ w109557 * hx := mul_le_mul_of_nonneg_right w842912 w416328
  have e2 : (w109557 : ℝ) * hx ≤ w109557 * (H + d * w052507) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : d * w084172 ≤ d * w052507 := mul_le_mul_of_nonneg_left w493937 w372449.le
    linarith
  have w694113 : d * Real.log (w061632 w409063) ≤ d * w052507 := mul_le_mul_of_nonneg_left hnorm w372449.le
  have key : (K : ℝ) * w109557 * w648101 ≤ w109557 * H + w109557 * (d * w052507) + d * w052507 := by
    rw [← w363435]
    linarith
  have w033666 : (w109557 : ℝ) * (d * w052507) ≤ K * w109557 * (d * w052507) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have w574061 : d * w052507 ≤ K * w109557 * (d * w052507) := by
    have : (1 : ℝ) ≤ K * w109557 := by nlinarith
    nlinarith [mul_nonneg w372449.le w423507]
  rw [← Finset.sum_div]
  have hK0 : (0 : ℝ) < K := by linarith
  have w392105 : (0 : ℝ) < w109557 := by linarith
  have hdiff : w648101 / d - (H / d / K + 2 * w052507) =
      (K * w109557 * w648101 - (w109557 * H + 2 * (K * w109557 * (d * w052507)))) / (d * K * w109557) := by
    field_simp
  have : (K * w109557 * w648101 - (w109557 * H + 2 * (K * w109557 * (d * w052507)))) / (d * K * w109557) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end w733392.X
