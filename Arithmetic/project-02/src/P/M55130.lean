import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w814511

open w772194 (v506607 w142498 w292380 v809484 w117638 w984732)
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate ContDiff

theorem w197942 {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    w117638 f z v = 0 := by
  unfold w772194.w117638
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

theorem w842266 {m : ℕ} (c : ℂ) (y v : v506607 m) : w117638 (fun _ => c) y v = 0 := by
  simp [w772194.w117638]

theorem w149386 {h : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ z : ℂ, ε / 2 ≤ ‖z‖ → 1 + z * h z = 0) {z : ℂ} (hz' : ε / 2 < ‖z‖) :
    w117638 h z 1 = 0 := by
  have w333658 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz'
    linarith
  have w000881 : h =ᶠ[𝓝 z] fun w => -w⁻¹ := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hz'] with w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have := hz w hw.le
    field_simp
    linear_combination this
  have hd : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z := (differentiableAt_inv w333658).neg
  have := w197942 hd 1
  unfold w772194.w117638 at this ⊢
  rwa [w000881.fderiv_eq]

theorem w483503 (hF : v825168) {m : ℕ} {f : v506607 m → ℂ} {y : v506607 m}
    (hf : DifferentiableAt ℂ f y) (j : Fin m) : w117638 f y (w984732 j) = 0 := by
  have := (hF.w499379 m f y (hf.restrictScalars ℝ)).1 hf
  exact congrFun this j

theorem w154972 {m : ℕ} (F : v506607 m →L[ℂ] ℂ) (w : v506607 m) :
    F w = ∑ j, w j * F (w984732 j) := by
  conv_lhs => rw [show w = ∑ j, w j • w984732 j by
    ext i
    simp [w772194.w984732, Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

theorem v044035 : w675586 := by
  intro K w524392 w094007 hLog
  obtain ⟨c0, hc0⟩ := w094007
  refine ⟨4 * c0 ^ 2, ?_⟩
  intro n Y _ _ C a g ε hC hε hg
  obtain ⟨h, hh, w827268⟩ := hc0 ε hε
  have hF : v825168 := K.first
  have w403622 : ∀ z, AnalyticAt ℂ (w282760 a) z := fun z => ((w524392 n a).1 z).1
  have w970660 : ∀ z, DifferentiableAt ℂ (w282760 a) z := fun z => (w403622 z).differentiableAt
  have w633280 : ∀ z, DifferentiableAt ℝ (w282760 a) z := fun z => (w970660 z).restrictScalars ℝ
  have hlc : Continuous (w282760 a) := continuous_iff_continuousAt.2 fun z => (w970660 z).continuousAt
  have w448414 : ∀ z, ContDiffAt ℝ ∞ (w282760 a) z := fun z => ((w403622 z).contDiffAt).restrict_scalars ℝ
  have w361625 : ∀ z, DifferentiableAt ℝ h z := fun z => hh.differentiable (by simp) z
  have w928473 : ∀ z, ContDiffAt ℝ ∞ (fun z => h (w282760 a z)) z := fun z => hh.contDiffAt.comp z (w448414 z)
  have w375064 : ∀ z, DifferentiableAt ℝ (fun z => h (w282760 a z)) z := fun z => (w361625 _).comp z (w633280 z)
  have w579870 : ∀ z : ℂ, ε / 2 < ‖z‖ → w117638 h z 1 = 0 :=
    fun z hz => w149386 hε (fun w hw => (w827268 w).2.2 hw) hz
  have hchain : ∀ y (j : Fin (n + 1)), w117638 (fun z => h (w282760 a z)) y (w984732 j) =
      w117638 h (w282760 a y) 1 * conj (fderiv ℂ (w282760 a) y (w984732 j)) :=
    fun y j => hF.chain (n + 1) h (w282760 a) y (w984732 j) (w361625 _) (w970660 y)
  have w793207 := K.germ (n + 1) Y C hC
  have hSo : IsOpen (C.base ∩ {z | ‖w282760 a z‖ < ε}) :=
    hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have w707638 := K.germ (n + 1) Y _ (w793207.restrict _ hSo inter_subset_left)
  have hgA : ∀ x ∈ C.v202846, ‖w282760 a (C.p x)‖ < ε →
      AnalyticAt ℂ (fun z => g (C.sec x z)) (C.p x) :=
    fun x hx hlt => (w707638.w499379 g hg).2.1 x (show C.p x ∈ C.base ∩ {z | ‖w282760 a z‖ < ε} from ⟨hx, hlt⟩)
  have w469651 : ∀ y, ε ≤ ‖w282760 a y‖ → ∀ᶠ ξ in 𝓝 y, ε / 2 < ‖w282760 a ξ‖ := fun y hy =>
    continuousAt_const.eventually_lt (continuous_norm.comp hlc).continuousAt (by linarith)
  refine ⟨fun x => (1 + w282760 a (C.p x) * h (w282760 a (C.p x))) * g x,
    fun x j => g x * w117638 h (w282760 a (C.p x)) 1 * conj (fderiv ℂ (w282760 a) (C.p x) (w984732 j)),
    ?_, ?_, ?_⟩
  · intro x hx
    have hsn := w793207.w043687 x hx
    by_cases hlt : ‖w282760 a (C.p x)‖ < ε
    · refine ⟨fun z => g (C.sec x z) * h (w282760 a z), ?_⟩
      filter_upwards [(hgA x hx hlt).eventually_analyticAt, hsn] with ξ w892859 hξ
      refine ⟨(w892859.contDiffAt.restrict_scalars ℝ).mul (w928473 ξ), ?_⟩
      funext j
      have hA : DifferentiableAt ℝ (fun z => g (C.sec x z)) ξ :=
        w892859.differentiableAt.restrictScalars ℝ
      show w117638 _ ξ (w984732 j) = g (C.sec x ξ) * w117638 h (w282760 a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (w282760 a) (C.p (C.sec x ξ)) (w984732 j))
      rw [(hF.ring (n + 1) (fun z => g (C.sec x z)) (fun z => h (w282760 a z)) ξ (w984732 j) hA
        (w375064 ξ)).2.2.2.2.2, hchain, w483503 hF w892859.differentiableAt, hξ.2.1]
      ring
    · refine ⟨fun _ => 0, ?_⟩
      filter_upwards [w469651 _ (not_lt.1 hlt), hsn] with ξ hξ w981180
      refine ⟨contDiffAt_const, ?_⟩
      funext j
      show w117638 _ ξ (w984732 j) = g (C.sec x ξ) * w117638 h (w282760 a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (w282760 a) (C.p (C.sec x ξ)) (w984732 j))
      rw [w842266, w981180.2.1, w579870 _ hξ]
      simp
  · intro u hu x hx
    have hsn := w793207.w043687 x hx
    have w547274 : C.sec x (C.p x) = x := w793207.w752600 x hx
    have w953646 : DifferentiableAt ℝ (fun z => u (C.sec x z)) (C.p x) :=
      (hu.1 x hx).differentiableAt (by simp)
    have w471626 : ∀ j, w117638 (fun z => u (C.sec x z)) (C.p x) (w984732 j) =
        g x * w117638 h (w282760 a (C.p x)) 1 * conj (fderiv ℂ (w282760 a) (C.p x) (w984732 j)) :=
      fun j => congrFun (hu.2 x hx) j
    have hlu : ∀ j, w117638 (fun z => w282760 a z * u (C.sec x z)) (C.p x) (w984732 j) =
        w282760 a (C.p x) * (g x * w117638 h (w282760 a (C.p x)) 1 *
          conj (fderiv ℂ (w282760 a) (C.p x) (w984732 j))) := by
      intro j
      rw [(hF.ring (n + 1) (w282760 a) (fun z => u (C.sec x z)) (C.p x) (w984732 j) (w633280 _)
        w953646).2.2.2.2.2, w471626, w483503 hF (w970660 _)]
      ring
    show DifferentiableAt ℂ (fun z => (1 + w282760 a (C.p (C.sec x z)) * h (w282760 a (C.p (C.sec x z)))) *
      g (C.sec x z) - w282760 a (C.p (C.sec x z)) * u (C.sec x z)) (C.p x)
    by_cases hlt : ‖w282760 a (C.p x)‖ < ε
    · have hA := hgA x hx hlt
      have w180920 : DifferentiableAt ℝ (fun z => g (C.sec x z)) (C.p x) :=
        hA.differentiableAt.restrictScalars ℝ
      have h1 : DifferentiableAt ℝ (fun z => 1 + w282760 a z * h (w282760 a z)) (C.p x) :=
        ((w633280 _).mul (w375064 _)).const_add 1
      have hk : DifferentiableAt ℝ (fun z => (1 + w282760 a z * h (w282760 a z)) * g (C.sec x z) -
          w282760 a z * u (C.sec x z)) (C.p x) := (h1.mul w180920).sub ((w633280 _).mul w953646)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.w499379 (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show w117638 _ (C.p x) (w984732 j) = 0
        rw [(hF.ring (n + 1) (fun z => (1 + w282760 a z * h (w282760 a z)) * g (C.sec x z))
            (fun z => w282760 a z * u (C.sec x z)) (C.p x) (w984732 j) (h1.mul w180920)
            ((w633280 _).mul w953646)).2.2.2.1, hlu,
          (hF.ring (n + 1) (fun z => 1 + w282760 a z * h (w282760 a z)) (fun z => g (C.sec x z)) (C.p x)
            (w984732 j) h1 w180920).2.2.2.2.2,
          (hF.ring (n + 1) (fun _ => 1) (fun z => w282760 a z * h (w282760 a z)) (C.p x) (w984732 j)
            (differentiableAt_const _) ((w633280 _).mul (w375064 _))).2.1,
          (hF.ring (n + 1) (w282760 a) (fun z => h (w282760 a z)) (C.p x) (w984732 j) (w633280 _)
            (w375064 _)).2.2.2.2.2,
          w842266, w483503 hF hA.differentiableAt, w483503 hF (w970660 _), hchain, w547274]
        ring
      · filter_upwards [hsn] with ξ hξ
        rw [hξ.2.1]
    · have hk : DifferentiableAt ℝ (fun z => 0 - w282760 a z * u (C.sec x z)) (C.p x) :=
        (differentiableAt_const _).sub ((w633280 _).mul w953646)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.w499379 (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show w117638 _ (C.p x) (w984732 j) = 0
        rw [(hF.ring (n + 1) (fun _ => 0) (fun z => w282760 a z * u (C.sec x z)) (C.p x) (w984732 j)
          (differentiableAt_const _) ((w633280 _).mul w953646)).2.2.2.1, hlu, w842266,
          w579870 _ (by linarith [not_lt.1 hlt])]
        ring
      · filter_upwards [hsn, w469651 _ (not_lt.1 hlt)] with ξ hξ w554500
        rw [hξ.2.1, (w827268 _).2.2 w554500.le]
        ring
  · intro x hx
    have w980278 := (hLog (n + 1) (C.p x) (ε ^ 2) (by positivity)).2 (w282760 a) (w403622 _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 + w282760 a (C.p x) * h (w282760 a (C.p x))) * g x‖ ≤ ‖g x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (w827268 _).1
    · intro h0
      show (1 + w282760 a (C.p x) * h (w282760 a (C.p x))) * g x = g x
      rw [h0]
      ring
    · intro hle
      have h1 := (w827268 _).2.2 (by linarith : ε / 2 ≤ ‖w282760 a (C.p x)‖)
      refine ⟨show (1 + w282760 a (C.p x) * h (w282760 a (C.p x))) * g x = 0 by rw [h1, zero_mul], ?_⟩
      funext j
      show g x * w117638 h (w282760 a (C.p x)) 1 * conj (fderiv ℂ (w282760 a) (C.p x) (w984732 j)) = 0
      rw [w579870 _ (by linarith)]
      simp
    · intro w
      show ‖v908891 (fun j => g x * w117638 h (w282760 a (C.p x)) 1 *
        conj (fderiv ℂ (w282760 a) (C.p x) (w984732 j))) w‖ ^ 2 ≤ _
      have w286148 : v908891 (fun j => g x * w117638 h (w282760 a (C.p x)) 1 *
          conj (fderiv ℂ (w282760 a) (C.p x) (w984732 j))) w =
          g x * w117638 h (w282760 a (C.p x)) 1 * conj (fderiv ℂ (w282760 a) (C.p x) w) := by
        rw [w154972 (fderiv ℂ (w282760 a) (C.p x)) w]
        simp only [v908891, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [w286148, w980278.2 w, norm_mul, norm_mul, Complex.norm_conj]
      have hε2 : 0 < ε ^ 2 := by positivity
      by_cases hlt : ‖w282760 a (C.p x)‖ < ε
      · have hd := (w827268 (w282760 a (C.p x))).2.1
        have w262360 : 0 ≤ ‖w282760 a (C.p x)‖ := norm_nonneg _
        have hq : 0 < ε ^ 2 + ‖w282760 a (C.p x)‖ ^ 2 := by positivity
        have hL2 : ‖w282760 a (C.p x)‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ w262360 hlt.le 2
        have w423175 : (ε ^ 2 + ‖w282760 a (C.p x)‖ ^ 2) ^ 2 ≤ 4 * (ε ^ 2) ^ 2 :=
          calc _ ≤ (2 * ε ^ 2) ^ 2 := pow_le_pow_left₀ hq.le (by linarith) 2
            _ = 4 * (ε ^ 2) ^ 2 := by ring
        have w223204 : ‖w117638 h (w282760 a (C.p x)) 1‖ ^ 2 ≤ (c0 / ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hc : (c0 / ε ^ 2) ^ 2 ≤ 4 * c0 ^ 2 / (ε ^ 2 + ‖w282760 a (C.p x)‖ ^ 2) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left w423175 (sq_nonneg c0)]
        have heq : 4 * c0 ^ 2 / ε ^ 2 * ‖g x‖ ^ 2 * (ε ^ 2 * ‖fderiv ℂ (w282760 a) (C.p x) w‖ ^ 2 /
            (ε ^ 2 + ‖w282760 a (C.p x)‖ ^ 2) ^ 2) = ‖g x‖ ^ 2 *
            (4 * c0 ^ 2 / (ε ^ 2 + ‖w282760 a (C.p x)‖ ^ 2) ^ 2) *
            ‖fderiv ℂ (w282760 a) (C.p x) w‖ ^ 2 := by
          field_simp
        rw [heq, mul_pow, mul_pow]
        gcongr
        exact w223204.trans hc
      · rw [w579870 _ (by linarith [not_lt.1 hlt]), norm_zero, mul_zero, zero_mul,
          zero_pow two_ne_zero]
        positivity

end w814511

theorem w814511 : w675586 := by
  exact w439130.w705092.v651840.w814511.v044035

end w439130.w705092.v651840
