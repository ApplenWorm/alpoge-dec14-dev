import Mathlib
import P.M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w920401.X

open Filter Topology Set MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → w523590 ι} {s g : w523590 ι}

omit [DecidableEq ι] in
theorem w994276 (w573381 : ∀ j, w943200 (v j)) (hs : w943200 s) {K : Set (ι → ℝ)} (hK : IsCompact K) (h : ∀ x ∈ K, s x ≠ 0) :
    ∃ C, LipschitzOnWith C (fun x j => v j x / s x) K :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x hx => (contDiffAt_pi.2 fun j =>
    (w573381 j 1).contDiffAt.div (hs 1).contDiffAt (h x hx)).exists_lipschitzOnWith.imp fun _ =>
      .imp fun _ a => ⟨nhdsWithin_le_nhds a.1, a.2⟩

omit [DecidableEq ι] in
theorem v239065 {w : (ι → ℝ) → ι → ℝ} {K : Set (ι → ℝ)} (hK : IsCompact K) {C : NNReal} (h : LipschitzOnWith C w K)
    {τ : ℝ} (hτ : 0 < τ) (p : ι → ℝ) : ∃ γ : ℝ → ι → ℝ, γ 0 = p ∧
      ∀ t ∈ Icc (-τ) τ, ContinuousAt γ t ∧ (γ t ∈ K → HasDerivAt γ (w (γ t)) t) := by
  obtain ⟨B, w858269, hB⟩ := (hK.image_of_continuousOn h.continuousOn).isBounded.exists_pos_norm_le
  obtain ⟨u, h1, h2⟩ := h.extend_pi
  lift τ to NNReal using hτ.le
  lift B to NNReal using w858269.le
  obtain ⟨γ, h3, h4⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ (tmin := -(τ + 1)) (tmax := τ + 1)
    (f := fun _ x j => max (-B : ℝ) (min (B : ℝ) (u x j))) (t₀ := ⟨0, by constructor <;> linarith⟩) (x₀ := p)
    (a := B * (τ + 1)) (L := B) (K := 1 * C) ⟨fun _ _ => (LipschitzWith.of_dist_le_mul fun x y =>
      (dist_pi_le_iff (by positivity)).2 fun j => ((((LipschitzWith.eval j).comp h1).const_min _).const_max
        _).dist_le_mul x y).lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ =>
      (pi_norm_le_iff_of_nonneg w858269.le).2 fun j => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      by simp⟩
  refine ⟨γ, h3, fun t ht => ?_⟩
  have a := (h4 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
    (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  refine ⟨a.continuousAt, fun b => a.congr_deriv (funext fun j => ?_)⟩
  have c := abs_le.1 ((norm_le_pi_norm _ j).trans (hB _ (mem_image_of_mem _ b)))
  rw [← h2 b, min_eq_right c.2, max_eq_right c.1]

theorem v113546 (hg : w943200 g) {γ : ℝ → ι → ℝ} {t : ℝ} (h : HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t) :
    HasDerivAt (g ∘ γ) (w269440 v g (γ t) / s (γ t)) t := by
  refine (((hg 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  rw [pi_eq_sum_univ' fun j => v j (γ t) / s (γ t), map_sum, w269440, Finset.sum_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, div_mul_eq_mul_div]; rfl

theorem w015432 (w573381 : ∀ j, w943200 (v j)) (hg : w943200 g) : w943200 (w269440 v g) := fun k => by
  rw [w269440, Finset.sum_fn]
  exact ContDiff.sum fun j _ => (w573381 j k).mul (((hg (k + 1)).fderiv_right (by simp)).clm_apply contDiff_const)

theorem first {κ : Type} [Fintype κ] {u : κ → ℝ → ℝ} {η τ : ℝ} (hu : ∀ k, ∀ t ∈ Icc 0 τ, ContinuousAt (u k) t)
    (h0 : ∀ k, η < u k 0) (h1 : ¬ ∀ t ∈ Icc 0 τ, ∀ k, η < u k t) :
    ∃ b ∈ Ioc 0 τ, (∀ t ∈ Ico 0 b, ∀ k, η < u k t) ∧ (∀ t ∈ Icc 0 b, ∀ k, η ≤ u k t) ∧ ∃ k, u k b = η := by
  push Not at h1
  obtain ⟨b, h2, h3⟩ := (isCompact_iUnion fun k => isCompact_Icc.of_isClosed_subset
    ((continuousOn_of_forall_continuousAt (hu k)).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := η)))
      inter_subset_left).exists_isLeast (h1.imp fun t a => mem_iUnion.2 (a.2.imp fun k c => ⟨a.1, c⟩))
  obtain ⟨k, h4, h5⟩ := mem_iUnion.1 h2
  have w277002 : 0 < b := h4.1.lt_of_ne (by rintro rfl; exact (h0 k).not_ge h5)
  have w911673 : ∀ t ∈ Ico 0 b, ∀ k, η < u k t := fun t a k => not_le.1 fun c => a.2.not_ge
    (h3 (mem_iUnion.2 ⟨k, ⟨a.1, a.2.le.trans h4.2⟩, c⟩))
  have h7 : ∀ k, η ≤ u k b := fun k => ge_of_tendsto ((hu k b h4).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
    (mem_of_superset (Ico_mem_nhdsLT w277002) fun t a => (w911673 t a k).le)
  exact ⟨b, ⟨w277002, h4.2⟩, w911673, fun t a k => a.2.eq_or_lt.elim (fun e => e ▸ h7 k) fun c => (w911673 t ⟨a.1, c⟩ k).le,
    k, le_antisymm h5 (h7 k)⟩

theorem w533970 : w196070 := by
  refine fun ι _ _ v w573381 => ⟨fun s γ γ' a b hs h h' e w085426 => ?_, fun κ _ h f P hh hf hO hs hP => ?_⟩
  · have c : ∀ γ, w062698 v s γ a b → ContinuousOn γ (Icc a b) := fun γ h t ht => (h t ht).2.continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := w994276 w573381 hs ((isCompact_Icc.image_of_continuousOn (c γ h)).union
      (isCompact_Icc.image_of_continuousOn (c γ' h'))) (by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩); exacts [(h t ht).1, (h' t ht).1])
    exact ODE_solution_unique_of_mem_Icc_left (fun _ _ => hC) (c γ h)
      (fun t ht => (h t (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t ht => Or.inl ⟨t, Ioc_subset_Icc_self ht, rfl⟩) (c γ' h')
      (fun t ht => (h' t (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t ht => Or.inr ⟨t, Ioc_subset_Icc_self ht, rfl⟩) e ⟨le_rfl, w085426⟩
  obtain ⟨ε, e1, ε0⟩ := ((((eventually_all_finset P).2 fun p hp => eventually_all.2 fun k => gt_mem_nhds
    (hP p hp k)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have sub : {x | ∀ k, ε / 2 ≤ h k x} ⊆ {x | ∀ k, 0 < h k x} := fun x a k => (half_pos ε0).trans_le (a k)
  have hK := Metric.isCompact_of_isClosed_isBounded (setOf_forall _ ▸ isClosed_iInter fun k =>
    isClosed_le continuous_const (hh k 0).continuous) (hO.subset sub)
  obtain ⟨C, hC⟩ := w994276 w573381 (w015432 w573381 hf) hK fun x a => hs x (sub a)
  obtain ⟨B, w858269, hB⟩ := (hK.image (hf 0).continuous).isBounded.exists_pos_norm_le
  choose γ w586492 g1 using v239065 hK hC (mul_pos three_pos w858269)
  obtain ⟨η, h1, h2, h3⟩ := (Measure.dense_of_ae ((eventually_all_finset P).2 fun p _ => eventually_all.2 fun k =>
    measure_eq_zero_iff_ae_notMem.1 (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (s := {t | HasDerivAt (h k ∘ γ p) 0 t}) (fun t a => a.hasFDerivAt.hasFDerivWithinAt)
        fun _ _ => by simp))).exists_between (half_lt_self ε0)
  refine ⟨η, (half_pos ε0).trans h2, fun p hp => ?_⟩
  have tr : ∀ a b, -(3 * B) ≤ a → b ≤ 3 * B → (∀ t ∈ Icc a b, ∀ k, η ≤ h k (γ p t)) → w062698 v (w269440 v f) (γ p) a b :=
    fun a b ha hb c t ht => ⟨hs _ (sub fun k => h2.le.trans (c t ht k)), (g1 p t (Icc_subset_Icc ha hb ht)).2
      fun k => h2.le.trans (c t ht k)⟩
  have ex : ∀ a b, -(3 * B) ≤ a → b ≤ 3 * B → b - a = 3 * B → ¬ ∀ t ∈ Icc a b, ∀ k, η < h k (γ p t) :=
    fun a b ha hb w085426 c => by
      have d := fun t ht => (v113546 hf (tr a b ha hb (fun t ht k => (c t ht k).le) t ht).2).congr_deriv
        (div_self (tr a b ha hb (fun t ht k => (c t ht k).le) t ht).1)
      obtain ⟨-, -, e⟩ := exists_hasDerivAt_eq_slope _ _ (by linarith : a < b)
        (fun t ht => (d t ht).continuousAt.continuousWithinAt) fun t ht => d t (Ioo_subset_Icc_self ht)
      have n := fun t ht => abs_le.1 (hB _ (mem_image_of_mem f fun k => h2.le.trans (c t ht k).le))
      rw [w085426, eq_div_iff (by positivity), Function.comp_apply, Function.comp_apply] at e
      linarith [(n a ⟨le_rfl, by linarith⟩).1, (n b ⟨by linarith, le_rfl⟩).2]
  have c := fun k t ht => (hh k 0).continuous.continuousAt.comp (g1 p t ht).1
  have z : ∀ k, η < h k (γ p 0) := fun k => (w586492 p).symm ▸ h3.trans (e1 p hp k)
  obtain ⟨b, w747348, w583709, w462446, w810668⟩ := first (u := fun k t => h k (γ p t)) (fun k t ht => c k t ⟨by linarith [ht.1], ht.2⟩) z
    (ex 0 _ (by linarith) le_rfl (sub_zero _))
  obtain ⟨a, a1, a2, a3, w560602⟩ := first (u := fun k t => h k (γ p (-t))) (τ := 3 * B) (fun k t ht =>
    (c k (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp continuous_neg.continuousAt) (by simpa using z)
    fun d => ex _ 0 le_rfl (by linarith) (by ring) fun t ht => by
      simpa using d (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have T := tr (-a) b (neg_le_neg a1.2) w747348.2 fun t ht => (le_total 0 t).elim (fun d => w462446 t ⟨d, ht.2⟩) fun d => by
    simpa using a3 (-t) ⟨by linarith, by linarith [ht.1]⟩
  refine ⟨γ p, -a, b, neg_lt_zero.2 a1.1, w747348.1, w586492 p, T, fun t ht => (le_total 0 t).elim (fun d => w583709 t ⟨d, ht.2⟩)
    fun d => by simpa using a2 (-t) ⟨by linarith, by linarith [ht.1]⟩, fun t ht => Exists.imp (fun k d => ⟨d, fun e =>
      h1 p hp k ⟨t, (v113546 (hh k) (T t ?_).2).congr_deriv (by rw [e, zero_div]), d⟩⟩) ?_⟩
  all_goals rcases ht with rfl | rfl
  exacts [⟨le_rfl, by linarith [a1.1, w747348.1]⟩, ⟨by linarith [a1.1, w747348.1], le_rfl⟩, w560602, w810668]

end w920401.X
