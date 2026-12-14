import P.M47487

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff
namespace w675311.w776185
namespace v683949
variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K K₀ : Set (E n)} {f : E n → F} {κ : E n → ℝ} {ε : ℝ}

theorem v015092 (h : v359570 K f) : HasCompactSupport f := HasCompactSupport.intro h.1 h.2.2
theorem w130284 (h : v359570 K f) : Continuous f := h.2.1.continuous
theorem w822863 (h : v359570 K f) : Continuous (fderiv ℝ f) := h.2.1.continuous_fderiv (by simp)
theorem w309973 (h : v359570 K f) : Differentiable ℝ f := h.2.1.differentiable (by simp)
theorem v156606 {X : Type} [TopologicalSpace X] {g : E n → X} (h : Continuous g) (ε : ℝ) (y : E n) : Continuous fun z => g (y - ε • z) := by
  fun_prop
theorem w583643 {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) {g : E n → F} (hg : Continuous g) : Integrable fun z => m z • g z :=
  (c.smul hg).integrable_of_hasCompactSupport s.smul_right
theorem v825352 {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) (h : v359570 K f) (ε : ℝ) (y : E n) :
    Integrable fun z => m z * ‖f (y - ε • z)‖ := w583643 c s (v156606 (w130284 h) ε y).norm
theorem w919495 (h : v359570 K κ) (X : E n) {g : E n → F} (hg : Continuous g) : Integrable fun z => fderiv ℝ κ z X • g z :=
  w583643 ((w822863 h).clm_apply continuous_const) ((v015092 h).fderiv_apply ℝ X) hg
theorem w131407 (h : v359570 K f) : HasCompactSupport fun z => ‖fderiv ℝ f z‖ := ((v015092 h).fderiv ℝ).norm

theorem w222759 (hκ : w163219 κ) (h : v359570 K f) (y : E n) : ‖w228493 κ ε f y‖ ≤ ∫ z, κ z * ‖f (y - ε • z)‖ :=
  norm_integral_le_of_norm_le (v825352 (w130284 hκ.test) (v015092 hκ.test) h ε y) (.of_forall fun z => by
    rw [norm_smul, Real.norm_of_nonneg (hκ.nonneg z)])

theorem v479243 {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) (p : ∀ z, 0 ≤ m z) (e0 : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Set (E n)) (f : E n → F), v359570 K f → ∀ y, ∫ z, m z * ‖f (y - ε • z)‖ ≤ C * w079641 f := by
  refine ⟨(∫ z, m z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt |(ε ^ Module.finrank ℝ (E n))⁻¹|, fun K f h y => ?_⟩
  have s' : HasCompactSupport fun z => ‖f (y - ε • z)‖ :=
    ((v015092 h).comp_homeomorph ((Homeomorph.smulOfNeZero ε e0.ne').trans (Homeomorph.subLeft y))).norm
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (.of_forall p) (.of_forall fun z => norm_nonneg _)
    (c.memLp_of_hasCompactSupport s) ((v156606 (w130284 h) ε y).norm.memLp_of_hasCompactSupport s')).trans_eq ?_
  have e := Measure.integral_comp_smul (volume : Measure (E n)) (fun w => ‖f (y - w)‖ ^ 2) ε
  rw [integral_sub_left_eq_self (fun w => ‖f w‖ ^ 2) volume y] at e
  rw [mul_assoc, w079641, ← Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow, ← smul_eq_mul |_|, ← e]
  simp only [Real.rpow_two]

variable [FiniteDimensional ℝ F]
theorem w293545 (w691979 : w559706) (hκ : w163219 κ) (e0 : 0 < ε) (h : v359570 K f) : v359570 (cthickening ε K) (w228493 κ ε f) ∧
    ∀ y X, fderiv ℝ (w228493 κ ε f) y X = ε⁻¹ • ∫ z, fderiv ℝ κ z X • f (y - ε • z) := by
  obtain ⟨a, b⟩ := (w691979 n F F (E n) volume (fun z => ε • z) K f (by fun_prop) h).2 (fun z => κ z • ContinuousLinearMap.id ℝ F) ε
    (w583643 (w130284 hκ.test) (v015092 hκ.test) continuous_const) (.of_forall fun z hz => by
      have : z ∈ closedBall (0 : E n) 1 := by_contra fun m => hz (by rw [hκ.test.2.2 z m, zero_smul])
      rw [norm_smul, Real.norm_of_nonneg e0.le]
      exact mul_le_of_le_one_right e0.le (mem_closedBall_zero_iff.1 this))
  refine ⟨a, fun y X => (b y X).trans ?_⟩
  have d0 : ∀ z, HasFDerivAt (fun z => f (y - ε • z)) ((fderiv ℝ f (y - ε • z)).comp (-(ε • ContinuousLinearMap.id ℝ (E n)))) z := fun z =>
    (w309973 h (y - ε • z)).hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul ε).const_sub y)
  have d : ∀ z, fderiv ℝ (fun z => f (y - ε • z)) z X = -ε • fderiv ℝ f (y - ε • z) X := fun z => by
    rw [(d0 z).fderiv]
    simp
  have e := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure (E n))) (f := κ) (g := fun z => f (y - ε • z)) (v := X)
    (w919495 hκ.test X (v156606 (w130284 h) ε y)) (by
      simp only [d]
      exact w583643 (w130284 hκ.test) (v015092 hκ.test) (((v156606 (w822863 h) ε y).clm_apply continuous_const).const_smul _))
    (w583643 (w130284 hκ.test) (v015092 hκ.test) (v156606 (w130284 h) ε y))
    (by first | exact w309973 hκ.test | exact fun z _ => w309973 hκ.test z) (by first | exact fun z => (d0 z).differentiableAt | exact fun z _ => (d0 z).differentiableAt)
  rw [eq_inv_smul_iff₀ e0.ne', ← integral_smul, ← neg_inj, ← e, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [d, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, neg_smul, smul_neg, smul_comm ε]

theorem w807418 (w691979 : w559706) (hκ : w163219 κ) (e0 : 0 < ε) (h : v359570 K f) (y : E n) :
    ‖fderiv ℝ (w228493 κ ε f) y‖ ≤ ∫ z, (ε⁻¹ * ‖fderiv ℝ κ z‖) * ‖f (y - ε • z)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun z => by positivity) fun X => ?_
  rw [(w293545 w691979 hκ e0 h).2, ← integral_smul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((v825352 (continuous_const.mul (w822863 hκ.test).norm) (w131407 hκ.test).mul_left h ε y).mul_const _)
    (.of_forall fun z => ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 e0).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((fderiv ℝ κ z).le_opNorm X) (norm_nonneg _)) (inv_pos.2 e0).le).trans_eq ?_
  ring

theorem v888293 (w691979 : w559706) (hκ : w163219 κ) (e0 : 0 < ε) (h : v359570 K f) {b : E n → F →L[ℝ] F} (hb : v359570 K₀ b) {B : ℝ}
    (hB : ∀ y, ‖fderiv ℝ b y‖ ≤ B) : ContDiff ℝ ∞ (fun y => b y (w228493 κ ε f y) - w228493 κ ε (fun z => b z (f z)) y) ∧
      ∀ y, ‖fderiv ℝ (fun y => b y (w228493 κ ε f y) - w228493 κ ε (fun z => b z (f z)) y) y‖ ≤
        ∫ z, (B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖)) * ‖f (y - ε • z)‖ := by
  have := FiniteDimensional.complete ℝ F
  have tb : v359570 K fun z => b z (f z) := ⟨h.1, hb.2.1.clm_apply h.2.1, fun y hy => by
    show b y (f y) = 0
    rw [h.2.2 y hy, map_zero]⟩
  obtain ⟨t1, d1⟩ := w293545 w691979 hκ e0 h
  obtain ⟨t2, d2⟩ := w293545 w691979 hκ e0 tb
  have w858269 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨(hb.2.1.clm_apply t1.2.1).sub t2.2.1, fun y => ContinuousLinearMap.opNorm_le_bound _
    (integral_nonneg fun z => by have := hκ.nonneg z; positivity) fun X => ?_⟩
  have d : HasFDerivAt (fun y => b y (w228493 κ ε f y) - w228493 κ ε (fun z => b z (f z)) y) _ y :=
    ((w309973 hb y).hasFDerivAt.clm_apply (w309973 t1 y).hasFDerivAt).sub (w309973 t2 y).hasFDerivAt
  have w399631 := v825352 (m := fun z => ‖fderiv ℝ κ z‖ * ‖z‖) ((w822863 hκ.test).norm.mul continuous_norm) (w131407 hκ.test).mul_right h ε y
  have u1 : ‖fderiv ℝ b y X (w228493 κ ε f y)‖ ≤ B * ‖X‖ * ∫ z, κ z * ‖f (y - ε • z)‖ :=
    ((fderiv ℝ b y X).le_opNorm _).trans (mul_le_mul (((fderiv ℝ b y).le_opNorm X).trans (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)))
      (w222759 hκ h y) (norm_nonneg _) (by positivity))
  have w780697 : ‖b y (fderiv ℝ (w228493 κ ε f) y X) - fderiv ℝ (w228493 κ ε fun z => b z (f z)) y X‖ ≤
      B * ‖X‖ * ∫ z, (‖fderiv ℝ κ z‖ * ‖z‖) * ‖f (y - ε • z)‖ := by
    have i := w919495 hκ.test X (v156606 (w130284 h) ε y)
    rw [d1, d2, map_smul, ← (b y).integral_comp_comm i, ← smul_sub, ← integral_sub ((b y).integrable_comp i) (w919495 hκ.test X (v156606 (w130284 tb) ε y)),
      ← integral_smul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (w399631.const_mul _) (.of_forall fun z => ?_)
    have l := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => w309973 hb x) (fun x _ => hB x) (Set.mem_univ (y - ε • z)) (Set.mem_univ y)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg e0.le] at l
    rw [map_smul, ← smul_sub, ← ContinuousLinearMap.sub_apply, norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 e0).le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ((fderiv ℝ κ z).le_opNorm X) ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right l (norm_nonneg _))) (norm_nonneg _) (by positivity)) (inv_pos.2 e0).le).trans_eq ?_
    field_simp
  have e : ∫ z, (B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖)) * ‖f (y - ε • z)‖ =
      B * ((∫ z, κ z * ‖f (y - ε • z)‖) + ∫ z, (‖fderiv ℝ κ z‖ * ‖z‖) * ‖f (y - ε • z)‖) := by
    rw [← integral_add (v825352 (w130284 hκ.test) (v015092 hκ.test) h ε y) w399631, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by beta_reduce; ring)
  rw [d.fderiv, e]
  show ‖b y (fderiv ℝ (w228493 κ ε f) y X) + fderiv ℝ b y X (w228493 κ ε f y) - fderiv ℝ (w228493 κ ε fun z => b z (f z)) y X‖ ≤ _
  rw [add_sub_right_comm]
  refine ((norm_add_le _ _).trans (add_le_add w780697 u1)).trans_eq ?_
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)
theorem v229546 (D : E n →L[ℝ] V) (j : Fin n) : ‖(1 / 2 : ℂ) • (D (Pi.single j 1) - I • D (Pi.single j I))‖ ≤ ‖D‖ ∧
    ‖(1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))‖ ≤ ‖D‖ := by
  have a : ‖D (Pi.single j 1)‖ ≤ ‖D‖ := by simpa [Pi.norm_single] using D.le_opNorm (Pi.single j 1)
  have b : ‖I • D (Pi.single j I)‖ ≤ ‖D‖ := by simpa [Pi.norm_single, norm_smul] using D.le_opNorm (Pi.single j I)
  have c : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [norm_smul, norm_smul, c]
  constructor
  · linarith [norm_sub_le (D (Pi.single j 1)) (I • D (Pi.single j I))]
  · linarith [norm_add_le (D (Pi.single j 1)) (I • D (Pi.single j I))]

theorem v426578 : ∃ A : ℝ, 0 ≤ A ∧ ∀ u : E n → V, (∀ y, ‖G.w544493 u y‖ ≤ A * ‖fderiv ℝ u y‖) ∧ (ContDiff ℝ ∞ u → Continuous (G.w544493 u)) := by
  refine ⟨∑ j, ‖G.a j‖ + ∑ j, ‖G.b j‖, by positivity, fun u => ⟨fun y => ?_, fun h => ?_⟩⟩
  · rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_sum_le_of_le _ fun j _ => ((G.a j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (v229546 _ j).1 (norm_nonneg _)))
      (norm_sum_le_of_le _ fun j _ => ((G.b j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (v229546 _ j).2 (norm_nonneg _))))
  · have c : ∀ X, Continuous fun y => fderiv ℝ u y X := fun X => (h.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_finset_sum _ fun j _ => (G.a j).continuous.comp (((c _).sub ((c _).const_smul I)).const_smul (1 / 2 : ℂ))).add
      (continuous_finset_sum _ fun j _ => (G.b j).continuous.comp (((c _).add ((c _).const_smul I)).const_smul (1 / 2 : ℂ)))
end v683949

open v683949 in
theorem w844103 : w559706 → w535722 := by
  intro w691979 n V _ _ _ G κ hκ
  obtain ⟨A, w160042, hA⟩ := v426578 G
  have key : ∀ {m : E n → ℝ}, Continuous m → HasCompactSupport m → (∀ z, 0 ≤ m z) → ∀ (ε : ℝ) (K : Set (E n)) (f u : E n → V), v359570 K f →
      ContDiff ℝ ∞ u → (∀ y, ‖fderiv ℝ u y‖ ≤ ∫ z, m z * ‖f (y - ε • z)‖) → w079641 (G.w544493 u) ≤ (∫ z, A * m z) * w079641 f := fun {m} c s p ε K f u h hu l =>
    (w691979 n V V (E n) volume (fun z => ε • z) K f (by fun_prop) h).1 (fun z => A * m z) _ ((c.integrable_of_hasCompactSupport s).const_mul A)
      (fun z => mul_nonneg w160042 (p z)) ((hA u).2 hu) fun y => ((hA u).1 y).trans ((mul_le_mul_of_nonneg_left (l y) w160042).trans_eq (by
        simp only [mul_assoc, integral_const_mul]))
  refine ⟨fun K₀ b hb => ?_, fun ε e0 => ?_⟩
  · have tb : v359570 K₀ fun y => ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ (b y) :=
      ⟨hb.1, (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hb.2.1, fun y hy => by
        show ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ (b y) = 0
        rw [hb.2.2 y hy, map_zero]⟩
    obtain ⟨B, hB⟩ := (w822863 tb).bounded_above_of_compact_support ((v015092 tb).fderiv ℝ)
    have w858269 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    exact ⟨_, fun ε e0 K f h => key (m := fun z => B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖))
      (continuous_const.mul ((w130284 hκ.test).add ((w822863 hκ.test).norm.mul continuous_norm))) ((v015092 hκ.test).add (w131407 hκ.test).mul_right).mul_left
      (fun z => by have := hκ.nonneg z; positivity) ε K f _ h (v888293 w691979 hκ e0 h tb hB).1 (v888293 w691979 hκ e0 h tb hB).2⟩
  · have c : Continuous fun z => ε⁻¹ * ‖fderiv ℝ κ z‖ := continuous_const.mul (w822863 hκ.test).norm
    have s : HasCompactSupport fun z => ε⁻¹ * ‖fderiv ℝ κ z‖ := (w131407 hκ.test).mul_left
    have p : ∀ z, 0 ≤ ε⁻¹ * ‖fderiv ℝ κ z‖ := fun z => mul_nonneg (inv_pos.2 e0).le (norm_nonneg _)
    obtain ⟨C₁, h1⟩ := v479243 (F := V) (w130284 hκ.test) (v015092 hκ.test) hκ.nonneg e0
    obtain ⟨C₂, h2⟩ := v479243 (F := V) c s p e0
    refine ⟨max (∫ z, A * (ε⁻¹ * ‖fderiv ℝ κ z‖)) (max C₁ C₂), fun K f h => ?_⟩
    have w702372 : 0 ≤ w079641 f := Real.sqrt_nonneg _
    exact ⟨(key c s p ε K f _ h (w293545 w691979 hκ e0 h).1.2.1 (w807418 w691979 hκ e0 h)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) w702372), fun y =>
      ⟨((w222759 hκ h y).trans (h1 K f h y)).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) w702372),
        ((w807418 w691979 hκ e0 h y).trans (h2 K f h y)).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) w702372)⟩⟩
end w675311.w776185
