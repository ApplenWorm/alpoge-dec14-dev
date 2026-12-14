import Mathlib
import P.M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w222866

open Metric Filter Topology
open scoped Pointwise

noncomputable section

def v204123 {N : ℕ} (g : Fin N → ℂ → ℂ) (l : ℕ) (p : ℂ × (Fin N → ℂ)) : ℂ :=
  ∑ j, p.2 j * w046811 l (g j) p.1

def w810378 {N : ℕ} (g : Fin N → ℂ → ℂ) (μ : ℕ) (p : ℂ × (Fin N → ℂ)) : ℝ :=
  ∑ l ∈ Finset.range (μ + 1), ‖v204123 g l p‖

theorem w169699 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (v : Fin N → ℂ) :
    DifferentiableOn ℂ (fun u => ∑ j, v j * g j u) Ω :=
  DifferentiableOn.fun_sum (fun j _ => (hg j).const_mul (v j))

theorem w533080 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (w976298 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (v : Fin N → ℂ) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    w046811 l (fun u => ∑ j, v j * g j u) ζ = ∑ j, v j * w046811 l (g j) ζ := by
  have hc : ∀ j, ContDiffAt ℂ l (g j) ζ := fun j =>
    ((hg j).contDiffOn w976298).contDiffAt (w976298.mem_nhds hζ)
  unfold w046811
  rw [iteratedDeriv_fun_sum (fun j _ => contDiffAt_const.mul (hc j))]
  simp only [iteratedDeriv_const_mul (v _) (hc _), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem w390214 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (w976298 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (j : Fin N) :
    ContinuousOn (fun ζ => w046811 l (g j) ζ) Ω := by
  have h := ((hg j).analyticOnNhd w976298).iterated_deriv l
  simp only [w046811, iteratedDeriv_eq_iterate, smul_eq_mul]
  exact continuousOn_const.mul h.continuousOn

theorem w856228 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (w976298 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) :
    ContinuousOn (v204123 g l) (Ω ×ˢ Set.univ) := by
  unfold v204123
  apply continuousOn_finsetSum
  intro j _
  refine ((continuous_apply j).comp continuous_snd).continuousOn.mul ?_
  exact (w390214 g Ω w976298 hg l j).comp continuousOn_fst (fun p hp => hp.1)

theorem w676194 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (w976298 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (μ : ℕ) :
    ContinuousOn (w810378 g μ) (Ω ×ˢ Set.univ) := by
  unfold w810378
  apply continuousOn_finsetSum
  intro l _
  exact (w856228 g Ω w976298 hg l).norm

theorem w986529 {f : ℂ → ℂ} {Ω : Set ℂ} (w976298 : IsOpen Ω) (hc : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (w713276 : ∃ u ∈ Ω, f u ≠ 0) {ζ : ℂ} {r : ℝ}
    (hb : ball ζ r ⊆ Ω) (hr : 0 < r) : ∃ l, w046811 l f ζ ≠ 0 := by
  by_contra h
  push_neg at h
  have hd : ∀ n, iteratedDeriv n f ζ = 0 := by
    intro n
    have h1 := h n
    unfold w046811 at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
    · exact h2
  have hz : ∀ z ∈ ball ζ r, f z = 0 := by
    intro z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hf.mono hb)]
    simp [hd]
  have w000881 : f =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [ball_mem_nhds ζ hr] with z hz' using hz z hz'
  have h0 := (hf.analyticOnNhd w976298).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected (hb (mem_ball_self hr)) w000881
  obtain ⟨u, hu, hfu⟩ := w713276
  exact hfu (h0 hu)

theorem v537254 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (w976298 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (S : Set (Fin N → ℂ)) (hS : IsCompact S)
    (hSn : ∀ v ∈ S, ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) :
    ∃ (μ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ζ ∈ K, ∀ v ∈ S, ∃ l ≤ μ, δ ≤ ‖v204123 g l (ζ, v)‖ := by
  have w099806 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let O : ℕ → Set (ℂ × (Fin N → ℂ)) := fun μ => (Ω ×ˢ Set.univ) ∩ w810378 g μ ⁻¹' Set.Ioi 0
  have hO : ∀ μ, IsOpen (O μ) := fun μ =>
    (w676194 g Ω w976298 hg μ).isOpen_inter_preimage (w976298.prod isOpen_univ) isOpen_Ioi
  have hmono : Monotone O := by
    intro a b hab p hp
    refine ⟨hp.1, ?_⟩
    have h1 : w810378 g a p ≤ w810378 g b p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => norm_nonneg _)
    exact lt_of_lt_of_le hp.2 h1
  have hcov : K ×ˢ S ⊆ ⋃ μ, O μ := by
    rintro ⟨ζ, v⟩ ⟨hζ, w573381⟩
    obtain ⟨l, hl⟩ := w986529 w976298 hc (w169699 g Ω hg v) (hSn v w573381) (hb ζ hζ)
      (by linarith)
    rw [w533080 g Ω w976298 hg l v (w099806 hζ)] at hl
    refine Set.mem_iUnion.2 ⟨l, ⟨w099806 hζ, trivial⟩, ?_⟩
    show 0 < w810378 g l (ζ, v)
    have h2 : 0 < ‖v204123 g l (ζ, v)‖ := norm_pos_iff.2 hl
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun l' => ‖v204123 g l' (ζ, v)‖)
      (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ l))
  obtain ⟨μ, hμ⟩ := (hK.prod hS).elim_directed_cover O hO hcov hmono.directed_le
  rcases (K ×ˢ S).eq_empty_or_nonempty with he | w713276
  · refine ⟨μ, 1, one_pos, fun ζ hζ v w573381 => ?_⟩
    have h3 : (ζ, v) ∈ K ×ˢ S := Set.mk_mem_prod hζ w573381
    rw [he] at h3
    exact absurd h3 (Set.notMem_empty _)
  obtain ⟨p0, hp0, w159613⟩ := (hK.prod hS).exists_isMinOn w713276
    ((w676194 g Ω w976298 hg μ).mono (Set.prod_mono w099806 (Set.subset_univ _)))
  have hpos : 0 < w810378 g μ p0 := (hμ hp0).2
  refine ⟨μ, w810378 g μ p0 / (μ + 1), by positivity, fun ζ hζ v w573381 => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : w810378 g μ (ζ, v) < w810378 g μ p0 := by
    calc w810378 g μ (ζ, v) = ∑ l ∈ Finset.range (μ + 1), ‖v204123 g l (ζ, v)‖ := rfl
      _ < ∑ _l ∈ Finset.range (μ + 1), w810378 g μ p0 / (μ + 1) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
            (fun l hl => hcon l (by simp at hl; omega))
      _ = w810378 g μ p0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  exact absurd (isMinOn_iff.1 w159613 _ (Set.mk_mem_prod hζ w573381)) (not_le.2 h1)

theorem w065461 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ K, ∀ t ∈ closedBall ζ ρ, ∀ v : Fin N → ℂ,
      ‖∑ j, v j * g j t‖ ≤ ‖v‖ * B := by
  have hK' : IsCompact (K + closedBall (0 : ℂ) ρ) := hK.add (isCompact_closedBall 0 ρ)
  have w155269 : K + closedBall (0 : ℂ) ρ ⊆ Ω := by
    rintro _ ⟨ζ, hζ, w, hw, rfl⟩
    apply hb ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun x => ∑ j, ‖g j x‖)
    (continuousOn_finsetSum _ (fun j _ => ((hg j).continuousOn.mono w155269).norm))
  refine ⟨max C 0, le_max_right _ _, fun ζ hζ t ht v => ?_⟩
  have w858620 : t ∈ K + closedBall (0 : ℂ) ρ := by
    refine ⟨ζ, hζ, t - ζ, ?_, by ring⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact ht
  have h1 := hC t w858620
  rw [Real.norm_eq_abs] at h1
  calc ‖∑ j, v j * g j t‖ ≤ ∑ j, ‖v j * g j t‖ := norm_sum_le _ _
    _ = ∑ j, ‖v j‖ * ‖g j t‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖v‖ * ‖g j t‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (norm_nonneg _))
    _ = ‖v‖ * ∑ j, ‖g j t‖ := by rw [Finset.mul_sum]
    _ ≤ ‖v‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (h1.trans (le_max_left _ _))) (norm_nonneg _)

theorem w119037 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (w976298 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (w653026 : ρ ≤ 1) (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (C : Submodule ℂ (Fin N → ℂ))
    (hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0) :
    ∃ (μ : ℕ) (κ : ℝ), 1 ≤ κ ∧ ∀ c ∈ C, c ≠ 0 → ∀ ζ ∈ K, ∃ l ≤ μ,
      w046811 l (fun u => ∑ j, c j * g j u) ζ ≠ 0 ∧
      (∀ t ∈ closedBall ζ ρ,
        ‖∑ j, c j * g j t‖ ≤ κ * ‖w046811 l (fun u => ∑ j, c j * g j u) ζ‖ * ρ ^ l) ∧
      ‖c‖ ≤ κ * ‖w046811 l (fun u => ∑ j, c j * g j u) ζ‖ := by
  have w099806 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  have hS : IsCompact (sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ))) :=
    (isCompact_sphere 0 1).inter_right C.closed_of_finiteDimensional
  have hSn : ∀ v ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)),
      ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0 := by
    rintro v ⟨hv1, w291978⟩
    refine hC v w291978 ?_
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨μ, δ, hδ, hμ⟩ := v537254 g Ω K ρ w976298 hc hg hK hρ hb _ hS hSn
  obtain ⟨B, hB0, hB⟩ := w065461 g Ω K ρ hg hK hρ hb
  have w718045 : 0 < ρ ^ μ := pow_pos hρ μ
  have w578897 : 0 ≤ 1 / δ := by positivity
  have w053627 : 0 ≤ B / (δ * ρ ^ μ) := by positivity
  refine ⟨μ, 1 + 1 / δ + B / (δ * ρ ^ μ), by linarith, ?_⟩
  intro c w772902 hc0 ζ hζ
  have w605702 : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have w746533 : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast w605702.ne'
  obtain ⟨c', hc'⟩ : ∃ c' : Fin N → ℂ, c' = ((‖c‖ : ℝ) : ℂ)⁻¹ • c := ⟨_, rfl⟩
  have w721799 : c' ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)) := by
    refine ⟨?_, hc' ▸ C.smul_mem _ w772902⟩
    rw [mem_sphere_zero_iff_norm, hc', norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos w605702]
    field_simp
  have w626819 : c = ((‖c‖ : ℝ) : ℂ) • c' := by rw [hc', smul_inv_smul₀ w746533]
  obtain ⟨l, w573652, hl⟩ := hμ ζ hζ c' w721799
  have w943180 : w046811 l (fun u => ∑ j, c j * g j u) ζ =
      ((‖c‖ : ℝ) : ℂ) * ∑ j, c' j * w046811 l (g j) ζ := by
    rw [w533080 g Ω w976298 hg l c (w099806 hζ)]
    conv_lhs => rw [w626819]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hnorm : ‖w046811 l (fun u => ∑ j, c j * g j u) ζ‖ = ‖c‖ * ‖v204123 g l (ζ, c')‖ := by
    rw [w943180, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w605702]
    rfl
  have ha : 0 < ‖v204123 g l (ζ, c')‖ := lt_of_lt_of_le hδ hl
  refine ⟨l, w573652, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hnorm
    have : 0 < ‖c‖ * ‖v204123 g l (ζ, c')‖ := mul_pos w605702 ha
    linarith
  · intro t ht
    have h1 := hB ζ hζ t ht c
    rw [hnorm]
    have w598732 : ρ ^ μ ≤ ρ ^ l := pow_le_pow_of_le_one hρ.le w653026 w573652
    have w892758 : B / (δ * ρ ^ μ) ≤ 1 + 1 / δ + B / (δ * ρ ^ μ) := by linarith
    have h2 : B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ = ‖c‖ * B := by
      field_simp
    calc ‖∑ j, c j * g j t‖ ≤ ‖c‖ * B := h1
      _ = B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ := h2.symm
      _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * (‖c‖ * ‖v204123 g l (ζ, c')‖) * ρ ^ l := by
          apply mul_le_mul _ w598732 w718045.le (by positivity)
          exact mul_le_mul w892758 (mul_le_mul_of_nonneg_left hl w605702.le) (by positivity)
            (by linarith)
  · rw [hnorm]
    have h3 : 1 ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖v204123 g l (ζ, c')‖ := by
      calc (1 : ℝ) = 1 / δ * δ := by field_simp
        _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖v204123 g l (ζ, c')‖ :=
            mul_le_mul (by linarith) hl hδ.le (by linarith)
    nlinarith

end

end w099071.A.w222866

namespace w099071.A

open Metric Filter Topology

theorem w663006 : w542447 := by
  intro N g Ω K ρ w976298 hc hg hK hρ w653026 hb
  have w099806 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let T : (Fin N → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun v u => ∑ j, v j * g j u
      map_add' := fun v w => by
        funext u
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨C, w506240⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c w772902 hc0
    by_contra h
    push_neg at h
    have w441061 : c ∈ LinearMap.ker T := LinearMap.mem_ker.2 (funext fun u => h u.1 u.2)
    have h5 : c ∈ LinearMap.ker T ⊓ C := ⟨w441061, w772902⟩
    rw [w506240.inf_eq_bot, Submodule.mem_bot] at h5
    exact hc0 h5
  obtain ⟨μ, κ, hκ, w137697⟩ := w222866.w119037 g Ω K ρ w976298 hc hg hK hρ w653026 hb C hC
  refine ⟨μ, κ, fun v w573381 ζ hζ => ?_⟩
  obtain ⟨w, hw, c, w772902, hwc⟩ : ∃ w ∈ LinearMap.ker T, ∃ c ∈ C, w + c = v :=
    Submodule.mem_sup.1 (by rw [w506240.sup_eq_top]; exact Submodule.mem_top)
  have hfw : ∀ u ∈ Ω, ∑ j, w j * g j u = 0 := fun u hu =>
    congrFun (LinearMap.mem_ker.1 hw) ⟨u, hu⟩
  have heq : ∀ u ∈ Ω, ∑ j, v j * g j u = ∑ j, c j * g j u := by
    intro u hu
    rw [← hwc]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hfw u hu, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu, w713276⟩ := w573381
    apply w713276
    rw [heq u hu]
    simp
  obtain ⟨l, w573652, w713276, w700477, -⟩ := w137697 c w772902 hc0 ζ hζ
  have w000881 : (fun u => ∑ j, v j * g j u) =ᶠ[𝓝 ζ] (fun u => ∑ j, c j * g j u) := by
    filter_upwards [w976298.mem_nhds (w099806 hζ)] with u hu using heq u hu
  have w562902 : w046811 l (fun u => ∑ j, v j * g j u) ζ = w046811 l (fun u => ∑ j, c j * g j u) ζ := by
    unfold w046811
    rw [w000881.iteratedDeriv_eq l]
  refine ⟨hκ, (w222866.w169699 g Ω hg v).mono (hb ζ hζ), l, w573652, w562902 ▸ w713276, fun t ht => ?_⟩
  show ‖∑ j, v j * g j t‖ ≤ _
  rw [w562902, heq t (hb ζ hζ (closedBall_subset_ball (by linarith) ht))]
  exact w700477 t ht

theorem w414593 : w344513 := by
  intro N g Ω K ρ w976298 hc hg hK hρ w653026 hb hli
  have hC : ∀ c ∈ (⊤ : Submodule ℂ (Fin N → ℂ)), c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c _ hc0
    by_contra h
    push_neg at h
    apply hc0
    have w911673 := Fintype.linearIndependent_iff.1 hli c (by
      funext u
      rw [Finset.sum_apply]
      simpa using h u u.2)
    funext j
    exact w911673 j
  obtain ⟨μ, κ, hκ, w137697⟩ := w222866.w119037 g Ω K ρ w976298 hc hg hK hρ w653026 hb ⊤ hC
  refine ⟨μ, κ, fun v ζ hζ => ?_⟩
  by_cases w573381 : v = 0
  · refine ⟨fun h => absurd w573381 h, 0, Nat.zero_le _, ?_⟩
    rw [w573381, norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · obtain ⟨l, w573652, w713276, w700477, hn⟩ := w137697 v Submodule.mem_top w573381 ζ hζ
    exact ⟨fun _ => ⟨hκ, (w222866.w169699 g Ω hg v).mono (hb ζ hζ), l, w573652, w713276, w700477⟩,
      l, w573652, hn⟩

end w099071.A
