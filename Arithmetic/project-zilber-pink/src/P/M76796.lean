import Mathlib
import P.M50568
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w209270 {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : w478944 (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ w719675 θ c₀ 𝒰 T' = w719675 θ c₀ 𝒰 T := by
  obtain ⟨s, hs, h⟩ := h
  have h1 : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by
    simp only [h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨fun h0 => h1 ▸ mul_ne_zero (pow_ne_zero _ hs) h0, funext ?_⟩
  rintro (_ | k)
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [h1, h, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hs]

theorem w274742 : w353521 := by
  intro w079641 w702562 w759168 w349973 w659776 w345179 w841755 cl w666817 w182488 w382937 g r M c 𝒯 hG
  classical
  have hB := w841755 g r M c 𝒯 hG
  obtain ⟨w825371, w144612, 𝓗, hH, -, -, w125360, -⟩ := w382937 g r
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => co M (sym v) k) (w679305 g r) := fun k => ((hH _).1 (w125360 M k)).1
  have w667821 : ∀ c₀, ∀ v ∈ w679305 g r, co M (sym v) c₀ ≠ 0 → ∃ f : w612121 (g + r) → w247873 g r M,
      Function.Injective (fderiv ℂ (fun y p => F.v343061 (co M) c₀ (sym y) (f p)) v) := fun c₀ v w573381 h0 => by
    have hR : ∀ k, DifferentiableAt ℂ (fun y => F.v343061 (co M) c₀ (sym y) k) v := fun k =>
      ((hA k v w573381).div (hA c₀ v w573381) h0).differentiableAt
    obtain ⟨f, hf⟩ := w872726
      (fun k => (fderiv ℂ (fun y => F.v343061 (co M) c₀ (sym y) k) v : w541248 (g + r) →ₗ[ℂ] ℂ)) fun z hz => by
        refine w401125 ((hB.w729444 (sym v) w573381 (sym z) (fderiv ℂ (fun y => co M (sym y) c₀) v z / co M (sym v) c₀)
          (w620206 z) fun k => ?_).trans w574846.map_zero.symm)
        have h1 := w083477 (hA k v w573381).differentiableAt (sym z)
        have h2 : ∀ t : ℂ, sym (w074208 (sym v + t • sym z)) = sym v + t • sym z := fun t =>
          w809892 (by rw [transpose_add, transpose_smul, w620206, w620206])
        have h3 : (fun y => co M (sym y) k) =ᶠ[𝓝 v] (fun y => F.v343061 (co M) c₀ (sym y) k) * fun y => co M (sym y) c₀ :=
          ((hA c₀ v w573381).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        simp only [h2, w016746] at h1
        rw [h1, h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v w573381).differentiableAt]
        have h4 : fderiv ℂ (fun y => F.v343061 (co M) c₀ (sym y) k) v z = 0 := hz k
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
        unfold F.v343061
        ring
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => hR (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p
  refine ⟨w667821, fun 𝒰 w619423 c₀ hc₀ => ?_⟩
  set Ω : Set (w541248 (g + r)) := sym ⁻¹' w370598 (w982834 g r) (co M) 𝒰 with w976298
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, co M (sym v) k) (w679305 g r) := ((hH _).1 (w664564 _ fun k => w125360 M k)).1
  have w713276 : ∀ v ∈ Ω, co M (sym v) c₀ ≠ 0 := fun v w573381 => Finset.prod_ne_zero_iff.1 w573381.2 _ hc₀
  have hden : ∀ γ ∈ w457624 g r M, ∀ v ∈ w679305 g r, (den γ.1 (sym v)).det ≠ 0 := fun γ hγ v w573381 => by
    obtain ⟨-, γ₀, -, -, h, -⟩ := (w702562 g r).2.2.1 γ ((hB.mem γ).1 hγ).1
    rw [(w759168 g r).2.2.1 γ ((hB.mem γ).1 hγ).1, ← h]
    exact (((w079641 g).2.1 γ₀).2 _ w573381.2).1
  have hst : ∀ γ ∈ w457624 g r M, ∀ v ∈ Ω, w177209 γ v ∈ Ω ∧ w719675 (co M) c₀ 𝒰 (sym (w177209 γ v)) = w719675 (co M) c₀ 𝒰 (sym v) := by
    intro γ hγ v w573381
    obtain ⟨h1, h2⟩ := (hB.mem γ).1 hγ
    obtain ⟨h3, h4⟩ := w209270 c₀ 𝒰 (h2 _ w573381.1)
    rw [w976298, Set.mem_preimage, ((w345179 _ v).2 γ (hden γ hγ v w573381.1)).2.1]
    refine ⟨⟨?_, h3 w573381.2⟩, h4⟩
    rw [(w079641 _).1]
    exact ((w349973 g r _ w573381.1).2.2.2 _ ((w702562 g r).2.2.1 γ h1).1).1
  have w652731 : ∀ T ∈ w982834 g r, w074208 T ∈ w679305 g r := fun T h => by show sym _ ∈ w982834 g r; rwa [w809892 h.1]
  refine ⟨⟨w457624 g r M, Ω, fun v => w719675 (co M) c₀ 𝒰 (sym v),
    isOpen_iff_mem_nhds.2 fun v w573381 => Filter.Eventually.and (w825371.mem_nhds w573381.1)
      ((hπ v w573381.1).continuousAt.eventually_ne w573381.2), fun γ hγ v w573381 => hden γ hγ v w573381.1, hst,
    fun v w573381 => analyticAt_pi_iff.2 ?_, fun v w573381 => (w667821 c₀ v w573381.1 (w713276 v w573381)).elim fun f hf => ⟨fun p => some (f p), hf⟩,
    fun K hK => ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨fun γ hγ => ⟨((hB.mem γ).1 hγ).1, ?_⟩, fun v w573381 => w573381.1, ?_,
      fun v w573381 v' hv' h => ?_, w666817 _ _ _ w825371 w144612 hπ⟩, fun w286259 => ?_⟩
  · rintro (_ | k)
    exacts [((hA c₀ v w573381.1).pow _).div (hπ v w573381.1) w573381.2, (hA k v w573381.1).div (hA c₀ v w573381.1) (w713276 v w573381)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨K', hK1, hK2, w053404⟩ := hB.proper {y ∈ closedBall 0 R | 1 ≤ R * ‖∏ k ∈ 𝒰, y k‖}
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.isClosed_le (by fun_prop) (by fun_prop))
        fun _ h => h.1) fun y hy => w006170 w619423 fun h0 => by
          have := hy.2
          rw [h0, norm_zero, mul_zero] at this
          exact absurd this (by norm_num)
    have hc : IsCompact (w074208 '' K') := hK2.image (continuous_pi fun p => continuous_apply_apply p.1.1 p.1.2)
    have hsub : w074208 '' K' ⊆ w679305 g r := by
      rintro _ ⟨T, hT, rfl⟩
      exact w652731 T (hK1 hT)
    refine ⟨{v ∈ w074208 '' K' | ‖co M (sym v)‖ ^ 𝒰.card ≤
      ((2 + R) ^ (𝒰.card + 1)) ^ 𝒰.card * ‖∏ k ∈ 𝒰, co M (sym v) k‖}, fun v w573381 => ⟨hsub w573381.1, fun h0 => ?_⟩,
      hc.of_isClosed_subset (hc.isClosed.isClosed_le
        (((continuousOn_pi.2 fun k => (hA k).continuousOn.mono hsub).norm).pow _)
        (continuousOn_const.mul (hπ.continuousOn.mono hsub).norm)) fun _ h => h.1, fun v w573381 hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hB.off _ (hsub w573381.1)).2 none
      have := w573381.2
      rw [h0, norm_zero, mul_zero] at this
      exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 fun h => hj (congrFun h _)) _))
    · have hle : ∀ j, ‖w719675 (co M) c₀ 𝒰 (sym v) j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (hR _ hx)
      obtain ⟨γ, hγ, T, hT, h1⟩ := w053404 _ w573381.1 (co M (sym v) c₀)⁻¹ ⟨by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hR _ hx))]
        exact fun k => (congrArg norm (div_eq_inv_mul _ _)).symm.trans_le (hle (some k)), by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hle none) (norm_nonneg _))
        have h2 := w713276 v w573381
        have h3 := w573381.2
        rw [← norm_mul, ← norm_one (α := ℂ)]
        congr 1
        simp only [w719675, Option.elim, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
        field_simp⟩
      have h2 : w177209 γ⁻¹ v = w074208 T := by
        have h3 := (w345179 _ (w074208 T)).2 γ (hden γ hγ _ (w652731 T (hK1 hT)))
        rw [w401125 (v := v) (h1.trans (by rw [h3.2.1, w809892 (hK1 hT).1])), ← (h3.2.2.2 γ⁻¹).2, inv_mul_cancel,
          (w345179 _ _).1]
      obtain ⟨h4, h5⟩ := hst γ⁻¹ ((w457624 g r M).inv_mem hγ) v w573381
      refine ⟨γ⁻¹, (w457624 g r M).inv_mem hγ, ⟨T, hT, h2.symm⟩, ?_⟩
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => 
        ((w673484 (X := w982834 g r) (θ := co M) (T := sym (w177209 γ⁻¹ v)) hc₀ h4).2 k hk).trans ?_
      rw [h5]
      gcongr
      exact hR _ hx
  · have hd : ((4 : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hG.w441847.2.1.mul_left 2)
    exact (hB.w602365 γ hγ).1.imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h.2 i j)
  · obtain ⟨C, hC⟩ := hB.w609506
    refine ⟨C * (((𝒰.card + 1) * 4 ^ g : ℕ) : ℝ), fun v w573381 i j => ?_⟩
    obtain ⟨-, h2⟩ := w673484 (X := w982834 g r) (θ := co M) (T := sym v) hc₀ w573381
    obtain ⟨T, hT, hT'⟩ := w619423.1
    rw [mul_assoc, ← Real.log_pow]
    have w043364 : 2 ≤ 2 + ‖w719675 (co M) c₀ 𝒰 (sym v)‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine hC _ w573381.1 T hT _ (w043364.trans (le_self_pow₀ (by linarith) (by positivity))) ?_ (fun o => ?_) i j
    · rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)
    · obtain ⟨j, hj⟩ := w619423.2 o
      exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
        (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity))
  · obtain ⟨γ, hγ, h1⟩ := hB.sep _ w573381.1 _ hv'.1 ⟨co M (sym v') c₀ / co M (sym v) c₀,
      div_ne_zero (w713276 _ hv') (w713276 _ w573381), funext fun k => by
        have h3 : co M (sym v) k / _ = co M (sym v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (w713276 _ hv')]⟩
    exact ⟨γ, hγ, by rw [w177209, ← h1, w016746]⟩
  · obtain ⟨v0, w961853 : v0 ∈ Ω⟩ := w286259
    obtain ⟨𝔭, -, w233979⟩ := (w659776 g r).2.1
    obtain ⟨P, hP, w512847, hiff⟩ := (w182488 _ _ (w982834 g r) (co M) 𝒰 _ hc₀).2 (fun x hx0 hrel => by
      have := (cl g r M c 𝒯 hG 𝔭 _ (w233979 _ w961853.1).1).2.2.2 x (w006170 w619423 hx0)
      rw [(w233979 _ w961853.1).2.1] at this
      exact this hrel) (w982834 g r) ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, w961853.1⟩, by
        rintro _ _ ⟨𝒴, w124265, rfl⟩ ⟨𝒵, w479524, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn T' hT' => ⟨hT', fun Φ' w763155 => ?_⟩
        obtain ⟨T, hT, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ T ≠ 0 := by
          by_contra h
          exact hn ⟨hT, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ F.w357546 (co (g := g) (r := r) M), AnalyticOnNhd ℂ (fun v => Ψ (sym v)) (w679305 g r) := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v w573381
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v w573381) Q
        have := (han Φ' (w479524 w763155)).eqOn_zero_of_preconnected_of_eventuallyEq_zero w144612.isPreconnected (w652731 T hT) (by
          filter_upwards [w825371.mem_nhds (w652731 T hT), (han Φ (w124265 hΦ) _ (w652731 T hT)).continuousAt.eventually_ne
            (by rwa [w809892 hT.1])] with y h1 h2
          exact ((hU h1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' w763155) (w652731 T' hT')
        rw [← w809892 hT'.1]
        exact this⟩ ⟨_, w961853.1, w961853⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨T, hT, rfl⟩ := w512847 hz
      exact ⟨w074208 T, by show sym _ ∈ w370598 _ _ _; rwa [w809892 hT.1.1], by simp only [w809892 hT.1.1]⟩
    · rintro _ ⟨v, w573381, rfl⟩
      exact (hiff _ w573381).2 w573381.1

end w228282.w468798
