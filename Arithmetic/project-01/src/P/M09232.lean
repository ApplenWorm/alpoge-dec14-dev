import P.M63081

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}

theorem w280295 (k : v885827 Λ) : ∃ r : ℝ, ∀ z, ∃ l ∈ Λ, z + l ∈ Metric.closedBall (0 : Fin g → ℂ) r := by
  obtain ⟨b, w747348, w583709, w462446⟩ := exists_linearIndependent ℝ (Λ : Set (Fin g → ℂ))
  have := w462446.setFinite.fintype
  refine ⟨∑ x : b, ‖x.1‖, fun z => ?_⟩
  have : z ∈ Submodule.span ℝ (Set.range ((↑) : b → _)) := by
    rw [Subtype.range_coe, w583709, k.2]; trivial
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  refine ⟨∑ x : b, -⌊t x⌋ • x.1, sum_mem fun x _ => zsmul_mem (w747348 x.2) _, ?_⟩
  rw [mem_closedBall_zero_iff, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun x _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, norm_smul, Int.cast_neg, ← sub_eq_add_neg,
    Int.self_sub_floor, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

theorem w373509 (k : v885827 Λ) (r : ℝ) : {l : Λ | ‖l.1‖ ≤ r}.Finite := by
  have := (Λ.tendsto_coe_cofinite_of_discrete (isDiscrete_iff_discreteTopology.2 k.1)).eventually
    (isCompact_closedBall (0 : Fin g → ℂ) r).compl_mem_cocompact
  simpa [Filter.eventually_cofinite] using this

theorem w315626 (h : w111766 Λ R) {W W' q q'} (a : R W q) (b : R W' q') {c : (Fin g → ℂ) → ℂ}
    (c1 : DifferentiableOn ℂ c (W ∩ W')) (c2 : ∀ z ∈ W ∩ W', q' z = c z • q z) {z}
    (hz : z ∈ W ∩ W') : c z ≠ 0 := fun c0 => by
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := ((h.w499379 _ _ a).1.inter (h.w499379 _ _ b).1).mem_nhds hz
  have w130284 := (d1.continuousOn.continuousAt o).mul (c1.continuousOn.continuousAt o)
  obtain ⟨y, w223984, y2, w501625⟩ := (((h.w499379 _ _ a).2.2 z hz.1).and_eventually
    ((w130284.eventually_ne (y := 1) (by simp [c0])).and o)).exists
  have := d2 y w501625
  rw [c2 y w501625, smul_smul] at this
  exact y2 (smul_left_injective ℂ w223984 (this.symm.trans (one_smul _ _).symm))

theorem w111766.w361798 (h : w111766 Λ R) (k : v885827 Λ) : ∃ φ, w555373 Λ R φ := by
  classical
  choose W₀ q₀ w247127 w187560 using h.ex
  choose ρ w873201 hρ using fun x => Metric.nhds_basis_closedBall.mem_iff.1
    ((h.w499379 _ _ (w187560 x)).1.mem_nhds (w247127 x))
  obtain ⟨r, hr⟩ := w280295 k
  obtain ⟨T, -, hT⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).elim_nhds_subcover
    (fun x => Metric.ball x (ρ x)) fun x _ => Metric.ball_mem_nhds x (w873201 x)
  choose! c c1 c2 using fun (i : T × Λ) W q (a : R W q) =>
    h.rel _ _ _ _ (h.w443008 i.2.1 i.2.2 _ _ (w187560 i.1.1)) a
  let χ : T × Λ → (Fin g → ℂ) → ℝ := fun i z => max 0 (ρ i.1.1 - dist (z + i.2.1) i.1.1)
  have w739915 : ∀ i, Continuous (χ i) := fun i => by fun_prop
  have w477335 : ∀ i z, χ i z ≠ 0 → z + i.2.1 ∈ Metric.ball i.1.1 (ρ i.1.1) := fun i z n =>
    by_contra fun m => n (max_eq_left (sub_nonpos.2 (not_lt.1 m)))
  have w384715 : LocallyFinite fun i => Function.support (χ i) := fun z => by
    refine ⟨_, Metric.ball_mem_nhds z one_pos, (Set.finite_iUnion fun x : T =>
      (w373509 k (ρ x + ‖x.1‖ + ‖z‖ + 1)).image fun l => (x, l)).subset ?_⟩
    rintro ⟨x, l⟩ ⟨y, w223984, y2⟩
    refine Set.mem_iUnion.2 ⟨x, l, ?_, rfl⟩
    have a1 := w477335 _ _ w223984
    rw [mem_ball_iff_norm] at a1 y2
    have : l.1 = (y + l.1 - x.1) + x.1 - (y - z) - z := by abel
    change ‖l.1‖ ≤ _
    rw [this]
    linarith [norm_sub_le (y + l.1 - x.1 + x.1 - (y - z)) z,
      norm_sub_le (y + l.1 - x.1 + x.1) (y - z), norm_add_le (y + l.1 - x.1) x.1]
  let F : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → T × Λ → (Fin g → ℂ) → ℝ :=
    fun W q i z => χ i z * ‖c i W q z‖
  have sub : ∀ W q i, Function.support (F W q i) ⊆ Function.support (χ i) :=
    fun W q i z => left_ne_zero_of_mul
  have pos : ∀ W q, R W q → ∀ z ∈ W, 0 < ∑ᶠ i, F W q i z := fun W q a z hz => by
    refine finsum_pos (fun i => mul_nonneg (le_max_left _ _) (norm_nonneg _)) ?_
      ((w384715.subset (sub W q)).point_finite z)
    obtain ⟨l, l1, w079641⟩ := hr z
    obtain ⟨x, x1, w838305⟩ := Set.mem_iUnion₂.1 (hT w079641)
    refine ⟨(⟨x, x1⟩, ⟨l, l1⟩), mul_pos (lt_max_of_lt_right (sub_pos.2 w838305)) (norm_pos_iff.2 ?_)⟩
    exact w315626 h (h.w443008 l l1 _ _ (w187560 x)) a (c1 (⟨x, x1⟩, ⟨l, l1⟩) W q a) (c2 (⟨x, x1⟩, ⟨l, l1⟩) W q a)
      ⟨hρ x (Metric.ball_subset_closedBall w838305), hz⟩
  refine ⟨fun W q z => Real.log (∑ᶠ i, F W q i z), fun W q a => ?_, fun W q W' q' a b l hl z hz hz' => ?_⟩
  · refine ContinuousOn.log ?_ fun z hz => (pos W q a z hz).ne'
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_finsum (f := fun i (z : W) => F W q i z) (fun i => ?_)
      (((w384715.subset (sub W q)).preimage_continuous continuous_subtype_val).subset fun _ => subset_rfl)
    refine (continuousOn_iff_continuous_restrict (f := F W q i) (s := W)).1 fun z hz =>
      ContinuousAt.continuousWithinAt ?_
    by_cases m : z + i.2.1 ∈ Metric.closedBall i.1.1 (ρ i.1.1)
    · exact (w739915 i).continuousAt.mul ((c1 i W q a).continuousOn.continuousAt
        (((h.w499379 _ _ (h.w443008 i.2.1 i.2.2 _ _ (w187560 i.1.1))).1.inter (h.w499379 _ _ a).1).mem_nhds
          ⟨hρ _ m, hz⟩)).norm
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(continuous_add_const i.2.1).continuousAt.eventually
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds m)] with y hy
      exact (mul_eq_zero_of_left (by_contra fun n =>
        hy (Metric.ball_subset_closedBall (w477335 i y n))) _).symm
  · rw [Real.exp_log (pos W q a z hz), Real.exp_log (pos W' q' b _ hz'), finsum_mul, finsum_mul,
      ← finsum_comp_equiv ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)))]
    refine finsum_congr fun i => ?_
    have e : χ ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) z = χ i (z + l) := by
      simp [χ, add_assoc]
    simp only [F, e]
    by_cases n : χ i (z + l) = 0
    · simp [n]
    have m := hρ _ (Metric.ball_subset_closedBall (w477335 _ _ n))
    rw [c2 i W' q' b _ ⟨m, hz'⟩, c2 ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) W q a z
      ⟨by simpa [add_assoc] using m, hz⟩, norm_smul, norm_smul]
    simp [add_assoc, mul_left_comm, mul_assoc]

theorem w639349 (h : H.IsHermitian) (z y : Fin g → ℂ) : v229546 H y z = star (v229546 H z y) := by
  simp only [v229546]
  rw [← star_dotProduct_star, star_star, star_mulVec, h.eq, dotProduct_mulVec]

theorem w080221 (z y x : Fin g → ℂ) : v229546 H (z + y) x = v229546 H z x + v229546 H y x := by
  simp only [v229546, mulVec_add, dotProduct_add]

theorem w016662 (h : H.IsHermitian) (z y : Fin g → ℂ) :
    (v229546 H (z + y) (z + y)).re = (v229546 H z z).re + 2 * (v229546 H y z).re + (v229546 H y y).re := by
  have : (v229546 H z y).re = (v229546 H y z).re := by rw [w639349 h z y]; simp
  simp only [v229546, mulVec_add, dotProduct_add, star_add, add_dotProduct, Complex.add_re] at this ⊢
  linarith

theorem w973882 {ϑ : (Fin g → ℂ) → I → ℂ} (h : w292459 Λ H ϑ) (k : v885827 Λ) :
    ∃ C, ∀ z, ‖ϑ z‖ ≤ C * Real.exp (Real.pi / 2 * (v229546 H z z).re) := by
  obtain ⟨r, hr⟩ := w280295 k
  have w130284 : Continuous fun z => ‖ϑ z‖ * Real.exp (-(Real.pi / 2 * (v229546 H z z).re)) := by
    have := h.diff.continuous
    simp only [v229546]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).bddAbove_image w130284.continuousOn
  refine ⟨C, fun z => ?_⟩
  obtain ⟨l, l1, w079641⟩ := hr z
  obtain ⟨χ, c1, c2⟩ := h.w443008 l l1
  have := hC ⟨_, w079641, rfl⟩
  simp only [c2, norm_smul, norm_mul, c1, one_mul, Complex.norm_exp, w016662 h.w735293] at this
  rw [mul_right_comm, ← Real.exp_add] at this
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  convert this using 3
  rw [w639349 h.w735293 z l]
  simp
  ring

theorem w576360 {ϑ : (Fin g → ℂ) → I → ℂ} (h : w292459 Λ H ϑ) (k : v885827 Λ) (z v : Fin g → ℂ) :
    ∃ C, ∀ t : ℂ, ‖Complex.exp (-(Real.pi * (t * v229546 H v z))) • ϑ (z + t • v)‖ ≤
      C * Real.exp (Real.pi / 2 * (‖t‖ ^ 2 * (v229546 H v v).re)) := by
  obtain ⟨C, hC⟩ := w973882 h k
  refine ⟨C * Real.exp (Real.pi / 2 * (v229546 H z z).re), fun t => ?_⟩
  rw [norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le).trans_eq ?_
  have e1 : v229546 H (t • v) z = t * v229546 H v z := by simp [v229546, mulVec_smul]
  have e2 : v229546 H (t • v) (t • v) = ((‖t‖ ^ 2 : ℝ) : ℂ) * v229546 H v v := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp [v229546, mulVec_smul, mul_assoc]
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add, w016662 h.w735293, e1, e2,
    Complex.re_ofReal_mul, Complex.neg_re, Complex.re_ofReal_mul]
  congr 2
  ring

theorem w203046 {ϑ : (Fin g → ℂ) → I → ℂ} (h : w292459 Λ H ϑ) (k : v885827 Λ) (z : Fin g → ℂ)
    {v : Fin g → ℂ} (w573381 : (v229546 H v v).re ≤ 0) (t : ℂ) :
    Complex.exp (-(Real.pi * (t * v229546 H v z))) • ϑ (z + t • v) = ϑ z := by
  obtain ⟨C, hC⟩ := w576360 h k z v
  have d : Differentiable ℂ fun t : ℂ =>
      Complex.exp (-(Real.pi * (t * v229546 H v z))) • ϑ (z + t • v) :=
    Differentiable.fun_smul (by fun_prop) (h.diff.comp (by fun_prop))
  have := d.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨|C|, by
    rintro _ ⟨s, rfl⟩
    refine (hC s).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) w573381)⟩) t 0
  simpa using this

theorem w292459.v585129 {ϑ : (Fin g → ℂ) → I → ℂ} (h : w292459 Λ H ϑ) (k : v885827 Λ) (h₀ : ϑ ≠ 0) : H.PosSemidef ∧
    (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (v229546 H l l').im = n) ∧ ∀ v, H *ᵥ v = 0 → ∀ z, ϑ (z + v) = ϑ z := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₀
  refine ⟨.of_dotProduct_mulVec_nonneg h.w735293 fun v => Complex.nonneg_iff.2 ⟨?_, ?_⟩,
    fun l hl l' hl' => ?_, fun v w573381 y => ?_⟩
  · by_contra n
    have n' : (v229546 H v v).re < 0 := not_le.1 n
    obtain ⟨C, hC⟩ := w576360 h k z v
    simp only [w203046 h k z n'.le] at hC
    have t : Tendsto (fun s : ℝ => C * Real.exp (Real.pi / 2 * (s ^ 2 * (v229546 H v v).re))) atTop
        (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp (((tendsto_pow_atTop two_ne_zero).atTop_mul_const_of_neg
          n').const_mul_atBot (by positivity))).const_mul C
    rw [mul_zero] at t
    exact hz (norm_le_zero_iff.1 (ge_of_tendsto' t fun s => by simpa using hC s))
  · have := congrArg Complex.im (w639349 h.w735293 v v)
    simp only [Complex.star_def, Complex.conj_im] at this
    change 0 = (v229546 H v v).im
    linarith
  · obtain ⟨χ, c1, c2⟩ := h.w443008 l hl
    obtain ⟨χ', d1, d2⟩ := h.w443008 l' hl'
    have e := c2 (z + l')
    rw [add_right_comm, d2, d2, c2, smul_smul, smul_smul, w080221, w080221] at e
    have e' := smul_left_injective ℂ hz e
    have n : χ * χ' ≠ 0 := mul_ne_zero (norm_ne_zero_iff.1 (by simp [c1]))
      (norm_ne_zero_iff.1 (by simp [d1]))
    rw [mul_mul_mul_comm, mul_mul_mul_comm χ, mul_comm χ', ← Complex.exp_add,
      ← Complex.exp_add] at e'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ n e')
    refine ⟨m, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    have a1 : (Real.pi : ℂ) * (v229546 H l l' - star (v229546 H l l')) = m * (2 * Real.pi * Complex.I) := by
      rw [← w639349 h.w735293]
      linear_combination hm
    have := congrArg Complex.im a1
    simp at this
    linarith
  · simpa [v229546, w573381] using w203046 h k y (v := v) (by simp [v229546, w573381]) 1

end w239205.T
