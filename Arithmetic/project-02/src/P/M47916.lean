import P.M49747
import P.M34173

noncomputable section
namespace w439130.w285463.v296206.v084879
open Polynomial IntermediateField KaehlerDifferential NumberField Height MeasureTheory Metric
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {p : k[X]} {n m N : ℕ} {β : Fin n → k} {R : ℝ}

def den (β : Fin n → k) : k[X] := ∏ j, (1 - C (β j) * .X)

theorem v220271 (hT : Transcendental k T) (hg : k⟮T⟯ = ⊤) :
    letI := (aeval T : k[X] →ₐ[k] K).toAlgebra; IsFractionRing k[X] K := by
  let := (aeval T : k[X] →ₐ[k] K).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective k[X] K).2 (transcendental_iff_injective.1 hT)
  exact .of_field _ _ fun z => (mem_adjoin_simple_iff k z).1 (hg ▸ mem_top)

theorem w776436 (hT : Transcendental k T) (hg : k⟮T⟯ = ⊤) {v : AbsoluteValue k ℝ} (w573381 : IsNonarchimedean v)
    {c : ℝ} (hc : 0 < c) : ∃ w : Valuation K ℝ≥0, ∀ p, w (aeval T p) = p.gaussNorm v c := by
  let := (aeval T : k[X] →ₐ[k] K).toAlgebra
  have := v220271 hT hg
  let ν : Valuation k[X] ℝ≥0 :=
    { toFun p := ⟨p.gaussNorm v c, p.gaussNorm_nonneg v hc.le⟩
      map_zero' := NNReal.eq (gaussNorm_zero v c)
      map_one' := NNReal.eq ((gaussNorm_C v c 1).trans v.map_one)
      map_mul' p q := NNReal.eq (gaussNorm_mul w573381 hc p q)
      map_add_le_max' p q := NNReal.coe_le_coe.1 (isNonarchimedean_gaussNorm v w573381 hc.le p q) }
  have h : nonZeroDivisors k[X] ≤ ν.supp.primeCompl := fun p hp e => nonZeroDivisors.ne_zero hp
    ((gaussNorm_eq_zero_iff v p (fun _ => v.eq_zero.1) hc).1 (congrArg NNReal.toReal e))
  exact ⟨ν.extendToLocalization h K, fun p => congrArg NNReal.toReal (ν.extendToLocalization_apply_map_apply h K p)⟩

theorem w486956 {v : AbsoluteValue k ℝ} (w573381 : IsNonarchimedean v) (hR : 0 < R) (p : k[X]) :
    (derivative p).gaussNorm v R⁻¹ ≤ R * p.gaussNorm v R⁻¹ := by
  obtain ⟨i, hi⟩ := (derivative p).exists_eq_gaussNorm v R⁻¹
  have h := p.le_gaussNorm v (inv_pos.2 hR).le (i + 1)
  have h1 : v ((i + 1 : ℕ) : k) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) v.map_one w573381
  rw [pow_succ, ← mul_assoc, mul_inv_le_iff₀' hR] at h
  rw [hi, coeff_derivative, map_mul, ← Nat.cast_succ]
  exact le_trans (by gcongr; exact mul_le_of_le_one_right (v.nonneg _) h1) h

theorem w465678 (hT : Transcendental k T) (hg : k⟮T⟯ = ⊤) {v : AbsoluteValue k ℝ} (w573381 : IsNonarchimedean v)
    (hR : 0 < R) (hβ : ∀ j, v (β j) ≤ R) (e : g * aeval T (den β ^ N) = aeval T p)
    (inj : Function.Injective fun s : K => s • v440608 k m (D k K T)) (l : w931088 (g • v440608 k m (D k K T)) v) :
    v (p.coeff 0) ≤ R ^ m := by
  obtain ⟨w, hw⟩ := w776436 hT hg w573381 (inv_pos.2 hR)
  lift R to ℝ≥0 using hR.le
  have hC (a : k) : w (algebraMap k K a) = v a := by rw [← aeval_C T, hw, gaussNorm_C]
  obtain ⟨c, hc, u, hu⟩ := l w.valuationSubring fun a => by rw [← hC]; exact NNReal.coe_le_one.symm
  obtain ⟨r, s, -, hs, w012213⟩ := w340079 hg u
  have hd (r : k[X]) : w (aeval T (derivative r) / aeval T r) ≤ R := by
    rw [map_div₀]
    exact div_le_of_le_mul₀ (zero_le) (zero_le) (by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hw, hw]; exact w486956 w573381 hR r)
  rw [w911140 hs w012213, smul_smul, w193802, smul_smul] at hu
  have h1 : w (u⁻¹ * ((aeval T s)⁻¹ * (aeval T (derivative r) - u * aeval T (derivative s)))) ≤ R := by
    rcases eq_or_ne u 0 with rfl | u0
    · simp
    · convert w.map_sub_le (hd r) (hd s) using 2
      rw [← w012213]; field_simp
  have h2 : w g ≤ R ^ m := by
    rw [inj hu, map_mul, map_pow]
    exact (mul_le_of_le_one_left' hc).trans (pow_le_pow_left' h1 m)
  have h3 : w (aeval T (den β ^ N)) ≤ 1 := by
    rw [map_pow, map_pow, den, map_prod, map_prod]
    refine pow_le_one' (Finset.prod_le_one fun j _ => ?_) N
    rw [map_sub, map_one]
    refine w.map_sub_le w.map_one.le (NNReal.coe_le_one.1 ?_)
    rw [hw, C_mul_X_eq_monomial, gaussNorm_monomial, pow_one]
    exact mul_inv_le_one_of_le₀ (hβ j) hR.le
  have h4 := p.le_gaussNorm v (inv_pos.2 hR).le 0
  rw [pow_zero, mul_one, ← hw, ← e, map_mul] at h4
  exact h4.trans (by exact_mod_cast (mul_le_of_le_one_right' h3).trans h2)

theorem w457170 (M : w705092.w738162.w338152) [NumberField k] (hT : Transcendental k T) (hg : k⟮T⟯ = ⊤)
    (σ : k →+* ℂ) (hm : 0 < m) (hR : 0 < R) (hβ : ∀ j, ‖σ (β j)‖ ≤ R) (e : g * aeval T (den β ^ N) = aeval T p)
    (l : w588337 σ m g T ≤ 1) : ‖σ (p.coeff 0)‖ ≤ R ^ m := by
  let := (aeval T : k[X] →ₐ[k] K).toAlgebra
  let := σ.toAlgebra
  have := v220271 hT hg
  have : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  have h0 : ∀ z ∈ Metric.ball (0 : ℂ) R⁻¹, aeval z (den β ^ N) ≠ 0 := fun z hz => by
    rw [map_pow, den, map_prod]
    refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ h => ?_)
    have h1 : ‖σ (β j)‖ * ‖z‖ = 1 := by
      rw [← norm_mul, ← norm_one (α := ℂ)]; congr 1
      exact (sub_eq_zero.1 (by simpa [RingHom.algebraMap_toAlgebra] using h)).symm
    have := (lt_inv_mul_iff₀ hR).1 ((mem_ball_zero_iff.1 hz).trans_eq (mul_one _).symm)
    nlinarith [hβ j, norm_nonneg z]
  have hp : (0 : ℝ) < 2 / m := by positivity
  have h1 := M.1 (fun z => aeval z p / aeval z (den β ^ N)) R⁻¹ (2 / m) (inv_pos.2 hR) hp
    ((p.differentiable_aeval.differentiableOn).div (den β ^ N).differentiable_aeval.differentiableOn h0)
  replace h1 := (h1.trans ((lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _))).trans l
  · have h2 : aeval (0 : ℂ) p / aeval 0 (den β ^ N) = σ (p.coeff 0) := by
      rw [← coeff_zero_eq_aeval_zero' p]; simp [den, RingHom.algebraMap_toAlgebra]
    rw [h2, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one, inv_pow, mul_inv_le_iff₀ (by positivity),
      one_mul] at h1
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp).1 (h1.trans_eq ?_)
    rw [← Real.rpow_natCast R m, ← Real.rpow_mul hR.le, mul_div_cancel₀ _ (by positivity), Real.rpow_two]
  · filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae ((Algebraic.countable k ℂ).ae_notMem volume)] with z hz ht
    have i : Function.Injective (aeval z : k[X] →ₐ[k] ℂ).toRingHom := transcendental_iff_injective.1 ht
    have a (r : k[X]) : IsFractionRing.lift (K := K) i (aeval T r) = aeval z r := IsFractionRing.lift_algebraMap i r
    refine le_of_eq_of_le ?_ (ENNReal.le_tsum ⟨⟨IsFractionRing.lift i, RingHom.ext fun c => ?_⟩, by simpa using a .X⟩)
    · rw [← a p, ← e, map_mul, a, mul_div_cancel_right₀ _ (h0 z hz)]
    · simpa [RingHom.algebraMap_toAlgebra] using a (C c)

theorem v812981 [NumberField k] {ι : Type} [Finite ι] {x : ι → k} (hx : x ≠ 0) {a : InfinitePlace k → k}
    {a' : FinitePlace k → k} (h : ∀ v, a v ≠ 0 ∧ v (a v) ≤ (⨆ i, v (x i)) ^ m)
    (h' : ∀ v, a' v ≠ 0 ∧ v (a' v) ≤ (⨆ i, v (x i)) ^ m) (f : {v : FinitePlace k | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace k, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace k, Real.log (v (a' v)) ≤
      m * logHeight x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have : Nonempty ι := ⟨j⟩
  have pos (v : AbsoluteValue k ℝ) : 0 < ⨆ i, v (x i) := (v.pos hj).trans_le (Finite.le_ciSup (fun i => v (x i)) j)
  have fin : (fun v : FinitePlace k => m * Real.log (⨆ i, v (x i))).support.Finite := by
    refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => FinitePlace.hasFiniteMulSupport i.2).subset fun v w573381 => ?_
    by_contra c
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not, Subtype.forall] at c
    have : ⨆ i, v (x i) = 1 := le_antisymm (ciSup_le fun i => by by_cases z : x i = 0 <;> simp [z, c])
      (Finite.le_ciSup_of_le j (c j hj).ge)
    simp [this] at w573381
  have p1 (v : InfinitePlace k) (_ : v ∈ Finset.univ) : (⨆ i, v (x i)) ^ v.mult ≠ 0 := (pow_pos (pos v.1) _).ne'
  have p2 (v : FinitePlace k) : 0 < ⨆ i, v (x i) := pos v.1
  rw [logHeight, NumberField.mulHeight_eq hx, Real.log_mul (Finset.prod_ne_zero_iff.2 p1)
    (finprod_ne_zero fun v => (p2 v).ne'), Real.log_prod p1, Real.log_finprod p2, mul_add, Finset.mul_sum, mul_finsum]
  refine add_le_add (Finset.sum_le_sum fun v _ => ?_) (finsum_le_finsum (f.subset fun v w573381 e => w573381 (by simp [e])) fin
    fun v => (Real.log_le_log (FinitePlace.pos_iff.2 (h' v).1) (h' v).2).trans_eq (Real.log_pow _ _))
  rw [Real.log_pow, mul_left_comm, ← Real.log_pow _ m]
  gcongr
  exacts [InfinitePlace.pos_iff.2 (h v).1, (h v).2]

theorem w463973 {α : Fin n → k} {i j : Fin n} (hα : α j ≠ α i) {ε a : k} (hε : ε ≠ 0) (v : AbsoluteValue k ℝ)
    (h : ∀ R, 0 < R → (∀ l, v (α l - α i) ≤ R) → v (a * ε ^ m) ≤ R ^ m) :
    v a ≤ (⨆ p : Fin n × Fin n, v (ε⁻¹ * (α p.1 - α p.2))) ^ m := by
  have le (l) : v (α l - α i) ≤ (⨆ p : Fin n × Fin n, v (ε⁻¹ * (α p.1 - α p.2))) * v ε := by
    rw [← mul_inv_le_iff₀ (v.pos hε), ← map_inv₀, ← map_mul, mul_comm]
    exact Finite.le_ciSup (fun p : Fin n × Fin n => v (ε⁻¹ * (α p.1 - α p.2))) (l, i)
  have := h _ ((v.pos (sub_ne_zero.2 hα)).trans_le (le j)) le
  rwa [map_mul, map_pow, mul_pow, mul_le_mul_iff_left₀ (pow_pos (v.pos hε) m)] at this

end w439130.w285463.v296206.v084879
