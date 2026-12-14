import P.M83199
import P.M47536
import P.M91308

namespace w439130.w705092.w151119

open MvPolynomial MeasureTheory Matrix w438592.w271827.w120972 w438592.w271827.w394385

private theorem w310208 {δ : ℕ} {G : w042895 ℂ} (hG : G.IsHomogeneous δ) (c : ℂ)
    (x : Fin 3 → ℂ) : eval (c • x) G = c ^ δ * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ l ∈ d.support, d l = δ := by
    have := hG (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [w795580]
  ring

private theorem w954302 (x y : Fin 3 → ℂ) (i : Fin 3) :
    (x ⨯₃ y) (i + 2) = x i * y (i + 1) - x (i + 1) * y i ∧
    (x ⨯₃ y) (i + 1) = x (i + 2) * y i - x i * y (i + 2) ∧
    x i * (x ⨯₃ y) i + x (i + 1) * (x ⨯₃ y) (i + 1) + x (i + 2) * (x ⨯₃ y) (i + 2) = 0 := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [cross_apply] <;> ring

private theorem w091039 (i l : Fin 3) : l = i ∨ l = i + 1 ∨ l = i + 2 := by
  fin_cases i <;> fin_cases l <;> decide

private theorem w109133 (x y : Fin 3 → ℂ) (i : Fin 3) (hi : x i ≠ 0)
    (hmax : ∀ l, ‖x l‖ ≤ ‖x i‖) :
    ‖x ⨯₃ y‖ ^ 2 / ‖x‖ ^ 4 ≤
      2 * ‖(y (i + 1) * x i - x (i + 1) * y i) / x i ^ 2‖ ^ 2 +
      2 * ‖(y (i + 2) * x i - x (i + 2) * y i) / x i ^ 2‖ ^ 2 := by
  obtain ⟨h2, h1, h0⟩ := w954302 x y i
  set c := x ⨯₃ y
  have hxn : ‖x‖ = ‖x i‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hmax) (norm_le_pi_norm x i)
  have hpos : 0 < ‖x i‖ := norm_pos_iff.2 hi
  have hci : ‖c i‖ ≤ ‖c (i + 1)‖ + ‖c (i + 2)‖ := by
    have e : x i * c i = -(x (i + 1) * c (i + 1) + x (i + 2) * c (i + 2)) := by
      linear_combination h0
    have h := congrArg norm e
    rw [norm_mul, norm_neg] at h
    have : ‖x i‖ * ‖c i‖ ≤ ‖x i‖ * (‖c (i + 1)‖ + ‖c (i + 2)‖) := by
      rw [h]
      calc _ ≤ ‖x (i + 1) * c (i + 1)‖ + ‖x (i + 2) * c (i + 2)‖ := norm_add_le _ _
        _ ≤ ‖x i‖ * ‖c (i + 1)‖ + ‖x i‖ * ‖c (i + 2)‖ := by
          rw [norm_mul, norm_mul]; gcongr <;> exact hmax _
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos
  have hc : ‖c‖ ≤ ‖c (i + 1)‖ + ‖c (i + 2)‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    rcases w091039 i l with rfl | rfl | rfl
    · exact hci
    · linarith [norm_nonneg (c (i + 2))]
    · linarith [norm_nonneg (c (i + 1))]
  have e1 : ‖(y (i + 1) * x i - x (i + 1) * y i) / x i ^ 2‖ = ‖c (i + 2)‖ / ‖x i‖ ^ 2 := by
    rw [norm_div, norm_pow, h2]; congr 2; ring
  have e2 : ‖(y (i + 2) * x i - x (i + 2) * y i) / x i ^ 2‖ = ‖c (i + 1)‖ / ‖x i‖ ^ 2 := by
    rw [norm_div, norm_pow, h1, ← norm_neg (x (i + 2) * y i - x i * y (i + 2))]; congr 2; ring
  rw [e1, e2, hxn]
  have key : 2 * (‖c (i + 2)‖ / ‖x i‖ ^ 2) ^ 2 + 2 * (‖c (i + 1)‖ / ‖x i‖ ^ 2) ^ 2 =
      (2 * ‖c (i + 2)‖ ^ 2 + 2 * ‖c (i + 1)‖ ^ 2) / ‖x i‖ ^ 4 := by
    field_simp
  rw [key]
  gcongr
  have h3 : ‖c‖ ^ 2 ≤ (‖c (i + 1)‖ + ‖c (i + 2)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  nlinarith [sq_nonneg (‖c (i + 1)‖ - ‖c (i + 2)‖)]

private theorem w944308 (w383548 : w364882) {δ : ℕ} {G : w042895 ℂ} {U S : Set ℂ}
    {X : ℂ → Fin 3 → ℂ} (hδ : 2 ≤ δ) (hG : G.IsHomogeneous δ) (w387345 : w209013 G) (hU : IsOpen U)
    (hX : DifferentiableOn ℂ X U)
    (w651203 : ∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') (i : Fin 3)
    (hS : MeasurableSet S) (w609939 : ∀ s ∈ S, s ∈ U ∧ ∀ l, ‖X s l‖ ≤ ‖X s i‖) :
    ∫⁻ s in S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      4 * (δ * ENNReal.ofReal Real.pi) := by
  have hcont : ContinuousOn X U := hX.continuousOn
  have hderiv : ∀ s ∈ U, ∀ l, HasDerivAt (fun t => X t l) (deriv X s l) s := fun s hs l =>
    hasDerivAt_pi.1 ((hX s hs).differentiableAt (hU.mem_nhds hs)).hasDerivAt l
  let V : Set ℂ := U ∩ X ⁻¹' {x | x i ≠ 0}
  have hV : IsOpen V :=
    hcont.isOpen_inter_preimage hU (isOpen_ne_fun (continuous_apply i) continuous_const)
  have w410659 : S ⊆ V := by
    intro s hs
    obtain ⟨hsU, hmax⟩ := w609939 s hs
    refine ⟨hsU, ?_⟩
    show X s i ≠ 0
    obtain ⟨l, hl⟩ : ∃ l, X s l ≠ 0 := by
      by_contra h
      push Not at h
      exact (w651203 s hsU).2.1 (funext h)
    intro h0
    have := hmax l
    rw [h0, norm_zero] at this
    exact hl (norm_le_zero_iff.1 this)
  have hquot : ∀ m : Fin 3, ∀ s ∈ V, HasDerivAt (fun t => X t m / X t i)
      ((deriv X s m * X s i - X s m * deriv X s i) / X s i ^ 2) s := fun m s hs =>
    (hderiv s hs.1 m).div (hderiv s hs.1 i) hs.2
  have w360021 : ∀ m : Fin 3, DifferentiableOn ℂ (fun t => X t m / X t i) V := fun m s hs =>
    (hquot m s hs).differentiableAt.differentiableWithinAt
  have w459568 : ∀ s ∈ S, eval (fun l => X s l / X s i) G = 0 := by
    intro s hs
    have : (fun l => X s l / X s i) = (X s i)⁻¹ • X s := by
      funext l; simp [div_eq_inv_mul]
    rw [this, w310208 hG, ((w651203 s (w609939 s hs).1).1), mul_zero]
  have w031074 : ∀ s ∈ S, ∀ t ∈ S, X s (i + 1) / X s i = X t (i + 1) / X t i →
      X s (i + 2) / X s i = X t (i + 2) / X t i → s = t := by
    intro s hs t ht ha hb
    have hsi : X s i ≠ 0 := (w410659 hs).2
    have hti : X t i ≠ 0 := (w410659 ht).2
    have w573381 : X s = (X s i / X t i) • X t := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases w091039 i l with rfl | rfl | rfl
      · field_simp
      · calc X s (i + 1) = X s i * (X s (i + 1) / X s i) := by field_simp
          _ = X s i * (X t (i + 1) / X t i) := by rw [ha]
          _ = X s i / X t i * X t (i + 1) := by ring
      · calc X s (i + 2) = X s i * (X s (i + 2) / X s i) := by field_simp
          _ = X s i * (X t (i + 2) / X t i) := by rw [hb]
          _ = X s i / X t i * X t (i + 2) := by ring
    refine ((w651203 s (w609939 s hs).1).2.2 t (w609939 t ht).1 ?_)
    rw [w573381, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  have w178301 : ∀ (p q : Fin 3), p ≠ q → p ≠ i → q ≠ i →
      ∀ T : Finset ℂ, ↑T ⊆ S → (∀ s ∈ T, ∀ t ∈ T, X s p / X s i = X t p / X t i) →
        (∀ s ∈ T, ∀ t ∈ T, X s p / X s i = X t p / X t i → X s q / X s i = X t q / X t i →
          s = t) → T.card ≤ δ := by
    intro p q hpq hpi w751579 T hT hconst hinj
    rcases T.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
    · simp
    rw [← Finset.card_image_of_injOn (f := fun s => X s q / X s i)
      (fun s hs t ht h => hinj s hs t ht (hconst s hs t ht) h)]
    refine w824868 w383548 hδ hG w387345 hpi.symm w751579.symm hpq (X s0 p / X s0 i) _ ?_
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    have hsi : X s i ≠ 0 := (w410659 (hT hs)).2
    refine Eq.trans (congrArg (fun x => eval x G) ?_) (w459568 s (hT hs))
    funext l
    by_cases hli : l = i
    · subst hli; simp [hsi]
    by_cases w159769 : l = p
    · subst w159769; simp [hli, hconst s0 hs0 s hs]
    have hlq : l = q := by
      have h1 : l.val ≠ i.val := fun h => hli (Fin.ext h)
      have h2 : l.val ≠ p.val := fun h => w159769 (Fin.ext h)
      have h3 : q.val ≠ i.val := fun h => w751579 (Fin.ext h)
      have h4 : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      have h5 : p.val ≠ i.val := fun h => hpi (Fin.ext h)
      have := l.isLt; have := q.isLt; have := p.isLt; have := i.isLt
      exact Fin.ext (by omega)
    subst hlq; simp [hli, w159769]
  have hne1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
  have w953529 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hbound : ∀ m : Fin 3, ∀ s ∈ S, ‖X s m / X s i‖ ≤ 1 := fun m s hs => by
    rw [norm_div]
    exact div_le_one_of_le₀ ((w609939 s hs).2 m) (norm_nonneg _)
  have hA := w271763 hV (w360021 (i + 1)) (hS) w410659 (hbound (i + 1))
    (fun T hT hc => w178301 (i + 1) (i + 2) w953529 hne1 hne2 T hT hc
      (fun s hs t ht ha hb => w031074 s (hT hs) t (hT ht) ha hb))
  have hB := w271763 hV (w360021 (i + 2)) (hS) w410659 (hbound (i + 2))
    (fun T hT hc => w178301 (i + 2) (i + 1) w953529.symm hne2 hne1 T hT hc
      (fun s hs t ht hb ha => w031074 s (hT hs) t (hT ht) ha hb))
  have w167635 : ∀ s ∈ S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2) +
      2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2) := by
    intro s hs
    rw [(hquot (i + 1) s (w410659 hs)).deriv, (hquot (i + 2) s (w410659 hs)).deriv,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (w109133 _ _ i (w410659 hs).2 (w609939 s hs).2)
  have hmeas : ∀ m : Fin 3, Measurable fun s =>
      ENNReal.ofReal (‖deriv (fun t => X t m / X t i) s‖ ^ 2) := fun m =>
    ((measurable_deriv _).norm.pow_const 2).ennreal_ofReal
  calc ∫⁻ s in S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4)
      ≤ ∫⁻ s in S, (2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2) +
          2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2)) :=
        lintegral_mono_ae ((ae_restrict_iff' (hS)).2 (Filter.Eventually.of_forall w167635))
    _ = 2 * (∫⁻ s in S, ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2)) +
          2 * ∫⁻ s in S, ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2) := by
        rw [lintegral_add_left ((hmeas (i + 1)).const_mul 2), lintegral_const_mul _ (hmeas _),
          lintegral_const_mul _ (hmeas _)]
    _ ≤ 2 * (δ * ENNReal.ofReal Real.pi) + 2 * (δ * ENNReal.ofReal Real.pi) := by
        gcongr
    _ = 4 * (δ * ENNReal.ofReal Real.pi) := by ring

theorem w434359 : w137102 := by
  intro w383548 δ G U X hδ hG w387345 hU hX w651203
  have hcont : ContinuousOn X U := hX.continuousOn
  let R : Fin 3 → Set ℂ := fun i => U \ (U ∩ X ⁻¹' {x | ∃ l, ‖x i‖ < ‖x l‖})
  have w313685 : ∀ i, MeasurableSet (R i) := fun i =>
    hU.measurableSet.diff (hcont.isOpen_inter_preimage hU (by
      simp only [Set.ofPred_exists]
      exact isOpen_iUnion fun l => isOpen_lt (continuous_apply i).norm
        (continuous_apply l).norm)).measurableSet
  have w142592 : ∀ i s, s ∈ R i ↔ s ∈ U ∧ ∀ l, ‖X s l‖ ≤ ‖X s i‖ := by
    intro i s
    simp only [R, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_and,
      not_exists, not_lt]
    exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  have hcover : U ⊆ ⋃ i, R i := fun s hs => by
    obtain ⟨i, hi⟩ := Finite.exists_max (fun l => ‖X s l‖)
    exact Set.mem_iUnion.2 ⟨i, (w142592 i s).2 ⟨hs, hi⟩⟩
  have w071558 : ∀ i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      4 * (δ * ENNReal.ofReal Real.pi) := fun i =>
    w944308 w383548 hδ hG w387345 hU hX w651203 i (w313685 i) fun s hs => (w142592 i s).1 hs
  have hpi : ENNReal.ofReal Real.pi ≤ 4 := by
    rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal Real.pi_le_four
  calc ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4)
      ≤ ∫⁻ s in ⋃ i, R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) :=
        lintegral_mono_set hcover
    _ ≤ ∑' i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) :=
        lintegral_iUnion_le _ _
    _ = ∑ i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) := tsum_fintype _
    _ ≤ ∑ _i : Fin 3, 4 * (δ * ENNReal.ofReal Real.pi) := Finset.sum_le_sum fun i _ => w071558 i
    _ ≤ 3 * (4 * (δ * 4)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr
        norm_num
    _ ≤ 100 * δ := by
        rw [show (3 : ENNReal) * (4 * (δ * 4)) = 48 * δ by ring]
        gcongr
        norm_num

end w439130.w705092.w151119
