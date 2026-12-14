import P.M61363
import P.M17390
import P.M46212
import P.M51161

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w439130.w772194

open w150944 w584738 w083590

private theorem w973673 {k : ℕ} (M : Fin k → Fin k → ℂ) (l : v506607 k) :
    |w098123 (Matrix.of M) l| ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by
  unfold w098123
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  calc ‖∑ i, star (l i) * ∑ j, M i j * l j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖l‖ * (‖M‖ * ‖l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star, ← Finset.mul_sum]
        gcongr
        · exact norm_le_pi_norm l i
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          gcongr
          · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          · exact norm_le_pi_norm l j
    _ = (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem w970712 {k : ℕ} (W : v506607 k) : ‖W‖ ^ 2 ≤ w142498 W := by
  have h0 : 0 ≤ w142498 W := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖W‖ ≤ Real.sqrt (w142498 W) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖W i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  calc ‖W‖ ^ 2 ≤ Real.sqrt (w142498 W) ^ 2 := by gcongr
    _ = w142498 W := Real.sq_sqrt h0

private theorem w504706 {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | w713276
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀, w159613⟩ := hK.exists_isMinOn w713276 hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => w159613 hx⟩

private theorem w366513 {N : ℕ} {S : Set (v506607 N)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ s ∈ S, w142498 s ≤ D := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (w069511 (n := 0)).continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => ((le_abs_self _).trans (hC s hs)).trans (le_max_left _ _)⟩

private theorem w347016 {k : ℕ} (x : v506607 k) : star x ⬝ᵥ x = (w142498 x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', w142498]
  push_cast
  rfl

private theorem w539994 {k : ℕ} (w : v506607 k) {f : ℂ → v506607 k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => star w ⬝ᵥ f t) z := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (((ContinuousLinearMap.proj i : v506607 k →L[ℂ] ℂ).analyticAt _).comp hf)

private theorem w800432 {k : ℕ} (w : v506607 k) {f : ℂ → v506607 k} {f' : v506607 k} {z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun t => star w ⬝ᵥ f t) (star w ⬝ᵥ f') z := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hf i).const_mul _

private def w013762 {k : ℕ} (l : v506607 k) : (Fin k → Fin k → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => w098123 (Matrix.of M) l
      map_add' := fun M M' => by
        simp only [w098123]
        rw [show Matrix.of (M + M') = Matrix.of M + Matrix.of M' from rfl, Matrix.add_mulVec, dotProduct_add,
          Complex.add_re]
      map_smul' := fun r M => by
        simp only [w098123, RingHom.id_apply]
        rw [show Matrix.of (r • M) = r • Matrix.of M from rfl]
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul] }

private theorem w571487 {k : ℕ} (l : v506607 k) (M : Fin k → Fin k → ℂ) :
    w013762 l M = w098123 (Matrix.of M) l := rfl

private theorem w606986 {k : ℕ} (l : v506607 k) :
    ‖w013762 l‖ ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => by
    rw [Real.norm_eq_abs, w571487]; exact w973673 M l

private theorem w744088 (hL : w566298) {N R : ℕ} {c : v506607 N → Fin R → Fin R → ℂ}
    {S : Set (v506607 N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ) (hS : IsCompact S) (h0 : (0 : v506607 N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) :
    ∃ M ≥ 0, ∀ s ∈ S, ∀ l : v506607 R, l ≠ 0 →
      ContDiffAt ℝ 2 (fun y => Real.log (w098123 (Matrix.of (c y))⁻¹ l)) s ∧
      ∀ W, w292380 (fun y => Real.log (w098123 (Matrix.of (c y))⁻¹ l)) s W ≤ M * w142498 W := by
  classical
  let U : Set (v506607 N) := {0}ᶜ ∩ (fun y => (Matrix.of (c y)).det) ⁻¹' {0}ᶜ
  have hU : IsOpen U :=
    (w660456 hc).continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hSU : S ⊆ U := fun y hy => ⟨fun h => h0 (h ▸ hy), (hpos y hy).det_pos.ne'⟩
  let w675108 : v506607 N → Fin R → Fin R → ℂ := fun y i j => (Matrix.of (c y))⁻¹ i j
  have hD : ContDiffOn ℝ ∞ w675108 U := v639370 (hc.mono fun y hy => hy.1) fun y hy => hy.2
  have w166841 : ∀ y ∈ U, ContDiffAt ℝ ∞ w675108 y := fun y hy => hD.contDiffAt (hU.mem_nhds hy)
  have w750152 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ w675108) y) U :=
    (hD.fderiv_of_isOpen hU (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (w750152.mono hSU)
  have hcont : ContinuousOn (fun p : v506607 N × v506607 R => w098123 (Matrix.of (w675108 p.1)) p.2)
      (S ×ˢ sphere (0 : v506607 R) 1) := fun p hp =>
    (w916361 (n := 0) (((w166841 p.1 (hSU hp.1)).of_le (by norm_cast)).comp p
      contDiffAt_fst) contDiffAt_snd).continuousAt.continuousWithinAt
  obtain ⟨m, hm, w542088⟩ := w504706 (hS.prod (isCompact_sphere 0 1)) hcont fun p hp =>
    w524151 (hpos p.1 hp.1).inv (by
      intro h; have := hp.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this)
  have w800715 : ∀ s ∈ S, ∀ l : v506607 R, l ≠ 0 → m * ‖l‖ ^ 2 ≤ w098123 (Matrix.of (w675108 s)) l := by
    intro s hs l hl
    have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
    have hu : ((‖l‖⁻¹ : ℝ) : ℂ) • l ∈ sphere (0 : v506607 R) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hl' : l = ((‖l‖ : ℝ) : ℂ) • ((‖l‖⁻¹ : ℝ) : ℂ) • l := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    have := w542088 (s, _) ⟨hs, hu⟩
    rw [hl', w522873, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← hl']
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨(R : ℝ) ^ 2 * max B 0 / m, by positivity, fun s hs l hl => ?_⟩
  let p : v506607 N → ℝ := fun y => w013762 l (w675108 y)
  have hDs : ContDiffAt ℝ 2 w675108 s := (w166841 s (hSU hs)).of_le (by norm_cast)
  have hp2 : ContDiffAt ℝ 2 p s := (w013762 l).contDiff.contDiffAt.comp s hDs
  have hps : 0 < p s := w524151 (hpos s hs).inv hl
  have w463900 : ContDiffAt ℝ 2 Real.log (p s) := Real.contDiffAt_log.2 hps.ne'
  refine ⟨w463900.comp s hp2, fun W => ?_⟩
  have w365541 := hL.2.2.1 (v506607 N) Real.log p s W hp2 w463900
  have h2 : deriv (deriv Real.log) (p s) = -((p s) ^ 2)⁻¹ := by
    rw [Real.deriv_log']; exact deriv_inv
  show w292380 (Real.log ∘ p) s W ≤ _
  rw [w365541, Real.deriv_log, h2]
  have w378092 : w292380 p s W ≤ (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 := by
    refine (le_abs_self _).trans ((w000615 (w013762 l) hDs W).trans ?_)
    gcongr
    · exact w606986 l
    · exact (hB s hs).trans (le_max_left _ _)
  have hnl : 0 < ‖l‖ := norm_pos_iff.2 hl
  have w130709 : m * ‖l‖ ^ 2 ≤ p s := w800715 s hs l hl
  have hW := w970712 W
  have hneg : -((p s) ^ 2)⁻¹ * ‖v809484 (fun z => (p z : ℂ)) s W‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ((p s) ^ 2)⁻¹ * ‖v809484 (fun z => (p z : ℂ)) s W‖ ^ 2 := by positivity
    linarith
  have key : (p s)⁻¹ * w292380 p s W ≤ (R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hps]
    refine w378092.trans ?_
    have : (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 = (m * ‖l‖ ^ 2) * ((R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2) := by
      field_simp
    rw [this]
    gcongr
  have w646646 : 0 ≤ (R : ℝ) ^ 2 * max B 0 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW w646646]

private theorem w404172 (hL : w566298) (hG : w915377) {N R : ℕ}
    {c : v506607 N → Fin R → Fin R → ℂ} {S : Set (v506607 N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ)
    (hhom : ∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) (hS : IsCompact S) (h0 : (0 : v506607 N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) (w735293 : ∀ y, (Matrix.of (c y)).IsHermitian) :
    ∃ b ≥ 0, ∀ (X : ℂ → v506607 N) (η : ℂ → v506607 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → (∃ a : ℂ, a • X z ∈ S) →
        -b * w189011 (X z) (deriv X z) ≤ w292380 (fun t => Real.log (w098123 (Matrix.of (c (X t))) (η t))) z 1 := by
  classical
  obtain ⟨M, w646646, hM⟩ := w744088 hL hc hS h0 hpos
  obtain ⟨w806956, w058774, w866059⟩ := w366513 hS
  refine ⟨M * w806956, mul_nonneg w646646 w058774, fun X η z hX hη w741803 ⟨a, ha⟩ => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  have hx₀ : X z ≠ 0 := by intro h; exact h0 (by simpa [h] using ha)
  have hcs : c (a • X z) = c (X z) := hhom a (X z) ha0
  have hnpos : 0 < w142498 (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩
  have hnx : (w142498 (X z) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  set κ : ℂ := star (X z) ⬝ᵥ deriv X z / (w142498 (X z) : ℂ) with hκ
  let φ : ℂ → ℂ := fun t => star (X z) ⬝ᵥ X t / (w142498 (X z) : ℂ)
  have w836293 : φ z = 1 := by simp only [φ, w347016]; exact div_self hnx
  have hφ : AnalyticAt ℂ φ z := (w539994 _ hX).div analyticAt_const hnx
  let Y : ℂ → v506607 N := fun t => (a / φ t) • X t
  have hY : AnalyticAt ℂ Y z := (analyticAt_const.div hφ (by rw [w836293]; exact one_ne_zero)).smul hX
  have w482913 : Y z = a • X z := by simp only [Y, w836293, div_one]
  have w366310 : HasDerivAt φ κ z := (w800432 _ hX.differentiableAt.hasDerivAt).div_const _
  have w453312 : HasDerivAt (fun t => a / φ t) (-(a * κ)) z := by
    have := (w366310.inv (by rw [w836293]; exact one_ne_zero)).const_mul a
    simp only [div_eq_mul_inv]
    convert this using 1
    rw [w836293]; ring
  have w948063 : deriv Y z = a • (deriv X z - κ • X z) := by
    refine (w453312.smul hX.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [w836293, div_one, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have w102396 : w142498 (deriv Y z) = w142498 (a • X z) * w189011 (X z) (deriv X z) := by
    rw [w948063]; exact w074070 hx₀ _ a
  set s := a • X z with hs
  set C₀ := Matrix.of (c s) with w042394
  have hC₀ : C₀.PosDef := hpos s ha
  set ℓ := C₀ *ᵥ η z with w832117
  set q₀ := w098123 C₀ (η z) with w996120
  have hq₀ : 0 < q₀ := w524151 hC₀ w741803
  have w489537 : star ℓ ⬝ᵥ η z = (q₀ : ℂ) := w643519 hC₀.isHermitian _
  have hℓ : ℓ ≠ 0 := by
    intro h
    have h' := w489537
    rw [h, star_zero, zero_dotProduct] at h'
    exact hq₀.ne' (by exact_mod_cast h'.symm)
  have w520263 : w098123 C₀⁻¹ ℓ = q₀ := w188786 hC₀ _
  obtain ⟨hK2, w182131⟩ := hM s ha ℓ hℓ
  set K : v506607 N → ℝ := fun y => Real.log (w098123 (Matrix.of (c y))⁻¹ ℓ) with hK
  let L : ℂ → v506607 1 := fun t _ => star ℓ ⬝ᵥ η t
  have w391068 : ∀ t, w142498 (L t) = ‖star ℓ ⬝ᵥ η t‖ ^ 2 := fun t => by simp [w142498, L]
  have w859381 : AnalyticAt ℂ (fun t => star ℓ ⬝ᵥ η t) z := w539994 _ hη
  have w531587 : AnalyticAt ℂ L z := analyticAt_pi_iff.2 fun _ => w859381
  have w917961 : L z ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [L, w489537, Pi.zero_apply] at this
    exact hq₀.ne' (by exact_mod_cast this)
  have w698580 : w142498 (L z) ≠ 0 := by rw [w391068, w489537]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (by exact_mod_cast hq₀.ne'))
  have hX2 : ContDiffAt ℝ 2 X z := hX.contDiffAt.restrict_scalars ℝ
  have w527486 : ContDiffAt ℝ 2 η z := hη.contDiffAt.restrict_scalars ℝ
  have w594193 : ContDiffAt ℝ 2 Y z := hY.contDiffAt.restrict_scalars ℝ
  have hL2 : ContDiffAt ℝ 2 L z := w531587.contDiffAt.restrict_scalars ℝ
  have w562137 : ContDiffAt ℝ 2 (fun t => c (X t)) z :=
    ((hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx₀)).of_le (by norm_cast)).comp z hX2
  have w423175 := w916361 w562137 w527486
  have w769121 : w098123 (Matrix.of (c (X z))) (η z) = q₀ := by rw [w996120, w042394, hcs]
  have hu2 : ContDiffAt ℝ 2 (fun t => Real.log (w098123 (Matrix.of (c (X t))) (η t))) z :=
    (Real.contDiffAt_log.2 (by rw [w769121]; exact hq₀.ne')).comp z w423175
  have w750640 : ContDiffAt ℝ 2 (fun w : v506607 1 => Real.log (w142498 w)) (L z) :=
    (Real.contDiffAt_log.2 w698580).comp _ w069511.contDiffAt
  have hv₁ : ContDiffAt ℝ 2 (fun t => Real.log (w142498 (L t))) z := w750640.comp z hL2
  have w389072 : ContDiffAt ℝ 2 K (Y z) := by rw [w482913]; exact hK2
  have w289126 : ContDiffAt ℝ 2 (fun t => K (Y t)) z := w389072.comp z w594193
  have w935540 : w292380 (fun t => Real.log (w142498 (L t))) z 1 = 0 := by
    have h := hL.2.1 ℂ (v506607 1) (fun w => Real.log (w142498 w)) L z 1 w750640 w531587
    rw [show (fun t => Real.log (w142498 (L t))) = (fun w : v506607 1 => Real.log (w142498 w)) ∘ L from rfl, h,
      (((hG 1 0).2 (L z) w917961).2 _).1, w838562]
  have w362332 : w292380 (fun t => K (Y t)) z 1 = w292380 K s (deriv Y z) := by
    have h := hL.2.1 ℂ (v506607 N) K Y z 1 w389072 hY
    rw [show (fun t => K (Y t)) = K ∘ Y from rfl, h, w482913, fderiv_apply_one_eq_deriv]
  have hsub := w814997 hv₁ w289126 1
  beta_reduce at hsub
  have hPs : ∀ᶠ y in 𝓝 s, (Matrix.of (c y)).PosDef :=
    w127883 (hc.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds
      (fun h => h0 (h ▸ ha)))) w735293 hC₀
  have w706453 : Tendsto Y (𝓝 z) (𝓝 s) := w482913 ▸ hY.continuousAt
  have w895058 : ∀ᶠ t in 𝓝 z, φ t ≠ 0 := hφ.continuousAt.eventually_ne (by rw [w836293]; exact one_ne_zero)
  have w994962 : ∀ᶠ t in 𝓝 z, star ℓ ⬝ᵥ η t ≠ 0 :=
    w859381.continuousAt.eventually_ne (by rw [w489537]; exact_mod_cast hq₀.ne')
  have hle : ∀ᶠ t in 𝓝 z, Real.log (w142498 (L t)) - K (Y t) ≤
      Real.log (w098123 (Matrix.of (c (X t))) (η t)) := by
    filter_upwards [w706453.eventually hPs, w895058, w994962] with t w462405 hφt hdt
    have hct : c (X t) = c (Y t) := (hhom (a / φ t) (X t) (div_ne_zero ha0 hφt)).symm
    have w915531 := w764778 w462405 ℓ (η t)
    have w840784 : 0 < w098123 (Matrix.of (c (Y t)))⁻¹ ℓ := w524151 w462405.inv hℓ
    have hn : 0 < ‖star ℓ ⬝ᵥ η t‖ ^ 2 := by have := norm_pos_iff.2 hdt; positivity
    simp only [hK]
    rw [hct, w391068, ← Real.log_div hn.ne' w840784.ne']
    exact Real.log_le_log (div_pos hn w840784) ((div_le_iff₀ w840784).2 w915531)
  have heq : Real.log (w142498 (L z)) - K (Y z) = Real.log (w098123 (Matrix.of (c (X z))) (η z)) := by
    simp only [hK]
    rw [w391068, w489537, w482913, ← w042394, w520263, w769121, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      Real.log_pow]
    push_cast; ring
  have hcmp := w881312 hu2 (hv₁.sub w289126) hle heq 1
  have w687821 : 0 ≤ w189011 (X z) (deriv X z) := (((hG N 0).2 (X z) hx₀).2 _).2.1
  have w599326 : w142498 s ≤ w806956 := w866059 s ha
  have hKW := w182131 (deriv Y z)
  rw [hsub, w935540, w362332] at hcmp
  rw [w102396] at hKW
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w599326 w646646) w687821]

theorem w170668 : w286573 := by
  unfold w286573 w563808
  intro hL hG N R c S hc hhom hS h0 hpos
  have hij : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) {0}ᶜ := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  obtain ⟨b, hb, w817308⟩ := w404172 (c := fun y i j => (c y i j + star (c y j i)) / 2)
    hL hG (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ((hij i j).add (Complex.conjCLE.contDiff.comp_contDiffOn (hij j i))).div_const 2)
    (fun a y ha => by simp only [hhom a y ha]) hS h0
    (fun y hy => by
      convert hpos y hy using 2
      ext i j
      have := (hpos y hy).isHermitian.apply i j
      simp only [Matrix.of_apply] at this ⊢
      rw [this]; ring)
    (fun y => Matrix.IsHermitian.ext fun i j => by
      simp only [Matrix.of_apply, star_div₀, star_add, star_star, star_ofNat]; ring)
  refine ⟨b, hb, fun X η z hX hη w741803 w356625 => ?_⟩
  have hq : ∀ t, w098123 (Matrix.of fun i j => (c (X t) i j + star (c (X t) j i)) / 2) (η t) =
      w098123 (Matrix.of (c (X t))) (η t) := fun t => w315229 _ _
  simpa only [hq] using w817308 X η z hX hη w741803 w356625

end w439130.w772194
