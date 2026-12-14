import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

theorem w217058 {N : ℕ} (b : Fin N) (c : Fin N → ℂ) (W : Set (Fin N → ℂ))
    (hcb : c b = 1) (hW : IsOpen W) (w673740 : c ∈ W) :
    ∃ (φ : (Fin N → ℂ) → ℝ) (ρ : ℝ) (C : Set (Fin N → ℂ)), 0 < ρ ∧ C ⊆ W ∧ IsCompact C ∧
      ContDiffOn ℝ 1 φ {0}ᶜ ∧ (∀ v, 0 ≤ φ v ∧ φ v ≤ 1) ∧
      (∀ v, ∀ a : ℂ, a ≠ 0 → φ (a • v) = φ v) ∧
      (∀ v, φ v ≠ 0 → v b ≠ 0 ∧ (v b)⁻¹ • v ∈ C) ∧
      (∀ v, ‖v - v b • c‖ < ρ * ‖v b‖ → φ v = 1) := by
  obtain ⟨R, hR, w511750⟩ := Metric.isOpen_iff.1 hW c w673740
  set r : ℝ := min (R / 2) (1 / 2) with w125413
  have hr : 0 < r := lt_min (half_pos hR) (by norm_num)
  have w367731 : r ≤ 1 / 2 := min_le_right _ _
  have hrR : r < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  let β : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hc1 : 1 ≤ ‖c‖ := by
    have h := norm_le_pi_norm c b
    rw [hcb, norm_one] at h
    exact h
  have w965006 : ∀ w : Fin N → ℂ, ‖w b‖ * (‖c‖ + 1) < ‖w‖ ∨ w b = 0 → β ((w b)⁻¹ • w) = 0 := by
    intro w hw
    apply β.zero_of_le_dist
    show r ≤ dist ((w b)⁻¹ • w) c
    by_cases hwb : w b = 0
    · rw [hwb, inv_zero, zero_smul, dist_comm, dist_zero_right]
      linarith
    · have hpos : 0 < ‖w b‖ := norm_pos_iff.2 hwb
      have hw' : ‖w b‖ * (‖c‖ + 1) < ‖w‖ := hw.resolve_right hwb
      have hx : ‖c‖ + 1 < ‖(w b)⁻¹ • w‖ := by
        rw [norm_smul, norm_inv, inv_mul_eq_div, lt_div_iff₀ hpos, mul_comm]
        exact hw'
      rw [dist_eq_norm]
      linarith [norm_sub_norm_le ((w b)⁻¹ • w) c]
  refine ⟨fun v => β ((v b)⁻¹ • v), r / 2, Metric.closedBall c r, half_pos hr,
    (Metric.closedBall_subset_ball hrR).trans w511750, isCompact_closedBall c r, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w573381
    have w961853 : v ≠ 0 := w573381
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hvb : v b = 0
    · have hopen : IsOpen {w : Fin N → ℂ | ‖w b‖ * (‖c‖ + 1) < ‖w‖} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      have hmem : v ∈ {w : Fin N → ℂ | ‖w b‖ * (‖c‖ + 1) < ‖w‖} := by
        simp only [Set.mem_ofPred_eq, hvb, norm_zero, zero_mul]
        exact norm_pos_iff.2 w961853
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with w hw
      exact w965006 w (Or.inl hw)
    · have h1 : ContDiffAt ℂ 1 (fun w : Fin N → ℂ => (w b)⁻¹ • w) v :=
        ((contDiffAt_inv ℂ hvb).comp v (contDiff_apply ℂ ℂ b).contDiffAt).smul contDiffAt_id
      exact β.contDiff.contDiffAt.comp v (h1.restrict_scalars ℝ)
  · intro v
    exact ⟨β.nonneg, β.le_one⟩
  · intro v a ha
    show β (((a • v) b)⁻¹ • a • v) = β ((v b)⁻¹ • v)
    congr 1
    rw [Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    by_cases hvb : v b = 0
    · simp [hvb]
    · field_simp
  · intro v w573381
    have hvb : v b ≠ 0 := fun h => w573381 (w965006 v (Or.inr h))
    refine ⟨hvb, ?_⟩
    have hs' : (v b)⁻¹ • v ∈ tsupport β := subset_tsupport _ (Function.mem_support.2 w573381)
    rw [β.tsupport_eq] at hs'
    exact hs'
  · intro v w573381
    have hvb : v b ≠ 0 := by
      intro h
      rw [h, zero_smul, sub_zero, norm_zero, mul_zero] at w573381
      exact (norm_nonneg v).not_gt w573381
    apply β.one_of_mem_closedBall
    show dist ((v b)⁻¹ • v) c ≤ r / 2
    have hpos : 0 < ‖v b‖ := norm_pos_iff.2 hvb
    have he : (v b)⁻¹ • v - c = (v b)⁻¹ • (v - v b • c) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hvb, one_smul]
    rw [dist_eq_norm, he, norm_smul, norm_inv, inv_mul_le_iff₀ hpos, mul_comm]
    exact w573381.le

theorem w213792 : v575130 := by
  intro N Z b W w512847 w269974 hW
  choose φ ρ C hρ w734784 hC w398641 w959799 w993424 w573208 w909718 using
    fun y : Z => w217058 (b y) ((y.1 (b y))⁻¹ • y.1) (W y)
      (by rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (hW y).1]) (hW y).2.1 (hW y).2.2
  let O : Z → Set (Fin N → ℂ) := fun y =>
    {v | ‖v - v (b y) • ((y.1 (b y))⁻¹ • y.1)‖ < ρ y * ‖v (b y)‖}
  have hO : ∀ y, IsOpen (O y) := fun y => isOpen_lt (by fun_prop) (by fun_prop)
  have hK : IsCompact (Z ∩ Metric.sphere 0 1) := by
    have h := (isCompact_sphere (0 : Fin N → ℂ) 1).inter_left w512847
    convert h using 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · subst h1
        simp at h2
      · exact ⟨h1, h2⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO (by
    rintro v ⟨w334929, -⟩
    refine Set.mem_iUnion.2 ⟨⟨v, w334929⟩, ?_⟩
    have hb : v (b ⟨v, w334929⟩) ≠ 0 := (hW ⟨v, w334929⟩).1
    show ‖v - v (b ⟨v, w334929⟩) • ((v (b ⟨v, w334929⟩))⁻¹ • v)‖ < ρ ⟨v, w334929⟩ * ‖v (b ⟨v, w334929⟩)‖
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul, sub_self, norm_zero]
    exact mul_pos (hρ _) (norm_pos_iff.2 hb))
  refine ⟨t.card, fun j => (t.equivFin.symm j).1, fun j v => φ (t.equivFin.symm j).1 v *
    ∏ i ∈ Finset.univ with i < j, (1 - φ (t.equivFin.symm i).1 v), ?_, ?_⟩
  · intro z hz
    have hzb : z (b ⟨z, hz⟩) ≠ 0 := (hW ⟨z, hz⟩).1
    have w333658 : z ≠ 0 := fun h => hzb (by simp only [h, Pi.zero_apply])
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 w333658).ne'
    have w064906 : ((‖z‖ : ℂ)⁻¹ • z) ∈ Z := w269974 z hz _ (inv_ne_zero hn)
    have w234111 : ((‖z‖ : ℂ)⁻¹ • z) ∈ Metric.sphere (0 : Fin N → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_pos_iff.2 w333658).ne']
    obtain ⟨y, w500833, hy⟩ := Set.mem_iUnion₂.1 (ht ⟨w064906, w234111⟩)
    have w162481 : φ y z = 1 := by
      rw [← w993424 y z _ (inv_ne_zero hn)]
      exact w909718 y _ hy
    have h0 : ∏ i : Fin t.card, (1 - φ (t.equivFin.symm i).1 z) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (t.equivFin ⟨y, w500833⟩)) ?_
      simp [w162481]
    have key := Finset.prod_one_sub_ordered (Finset.univ : Finset (Fin t.card))
      (fun i => φ (t.equivFin.symm i).1 z)
    rw [h0] at key
    simp only at key ⊢
    linarith
  · intro j
    refine ⟨(w398641 _).mul (contDiffOn_prod fun i _ => contDiffOn_const.sub (w398641 _)), ?_, ?_⟩
    · refine fun y => ⟨mul_nonneg (w959799 _ y).1
        (Finset.prod_nonneg fun i _ => sub_nonneg.2 (w959799 _ y).2), fun a ha => ?_⟩
      have h := fun (x : Z) v => w993424 x v a ha
      simp only [h]
    · refine ⟨C (t.equivFin.symm j).1, w734784 _, hC _, fun y hy => w573208 _ y ?_⟩
      exact left_ne_zero_of_mul hy

end w439130.w691679
