import P.M02337

set_option autoImplicit false
noncomputable section

open MvPolynomial Filter Topology

namespace w341306.w776185

namespace w160042
variable {n : ℕ}

theorem w116769 (F G : w704041 n) (α : Fin n →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by simp

theorem w927875 {F : w704041 n} {s : Finset (Fin n →₀ ℕ)} (h : ∀ α ∉ s, F.coeff α = 0) : size F = ∑ α ∈ s, ‖F.coeff α‖ :=
  Finset.sum_subset (fun α m => by_contra fun k => mem_support_iff.1 m (h α k)) fun α _ k => by
    rw [notMem_support_iff.1 k, norm_zero]

theorem w541076 (F : w704041 n) (α : Fin n →₀ ℕ) : ‖F.coeff α‖ ≤ size F := by
  by_cases h : α ∈ F.support
  · exact Finset.single_le_sum (f := fun α => ‖F.coeff α‖) (fun _ _ => norm_nonneg _) h
  · rw [notMem_support_iff.1 h, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem w891010 (n d : ℕ) : ∃ s : Finset (Fin n →₀ ℕ), ∀ F : w704041 n, F.IsHomogeneous d ↔ ∀ α ∉ s, F.coeff α = 0 := by
  have f : {α : Fin n →₀ ℕ | α.degree = d}.Finite := (Finsupp.finite_of_degree_le d).subset fun α h => le_of_eq h
  refine ⟨f.toFinset, fun F => ⟨fun h α k => h.coeff_eq_zero fun e => k (f.mem_toFinset.2 e), fun h α k => ?_⟩⟩
  have e : α.degree = d := f.mem_toFinset.1 (by_contra fun m => k (h α m))
  rw [Finsupp.degree_eq_weight_one] at e
  exact e

theorem w169741 (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → ℂ) (β : Fin n →₀ ℕ) :
    (∑ α ∈ s, c α • monomial α (1 : ℂ) : w704041 n).coeff β = if β ∈ s then c β else 0 := by
  simp [coeff_sum, coeff_monomial]

theorem v393700 {g : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ g a) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 a, ‖g t - g a - (t - a) * deriv g a‖ ≤ C * ‖t - a‖ ^ 2 := by
  obtain ⟨p, hp⟩ := h
  have c := hp.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope.analyticAt.continuousAt
  refine ⟨‖dslope (dslope g a) a a‖ + 1, (c.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun t ht => ?_⟩
  have e1 := sub_smul_dslope g a t
  have e2 := sub_smul_dslope (dslope g a) a t
  rw [dslope_same, smul_eq_mul] at e2
  rw [smul_eq_mul] at e1
  have e : g t - g a - (t - a) * deriv g a = dslope (dslope g a) a t * (t - a) ^ 2 := by
    linear_combination -e1 - (t - a) * e2
  rw [e, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)
end w160042

open w160042 in
theorem w489502 : w064238 := by
  intro n d
  classical
  obtain ⟨s, hs⟩ := w891010 n d
  refine ⟨fun F G a α => ⟨w541076 F α, ?_, ?_⟩, ⟨s, fun α m => (hs _).2 fun β k => ?_, fun F h => ⟨?_, w927875 ((hs F).1 h)⟩⟩,
    fun T l Φ F hF hΦ => ⟨fun h => ?_, fun h => ⟨hF, hΦ, fun α => ?_⟩⟩, fun Φ t₀ h => ?_⟩
  · have a1 : ∀ β ∉ F.support ∪ G.support, F.coeff β = 0 := fun β k => notMem_support_iff.1 fun m => k (Finset.mem_union_left _ m)
    have a2 : ∀ β ∉ F.support ∪ G.support, G.coeff β = 0 := fun β k => notMem_support_iff.1 fun m => k (Finset.mem_union_right _ m)
    rw [w927875 a1, w927875 a2, w927875 (F := F + G) (s := F.support ∪ G.support) fun β k => by rw [w116769, a1 β k, a2 β k, add_zero],
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun β _ => by rw [w116769]; exact norm_add_le _ _
  · rw [w927875 (F := a • F) (s := F.support) fun β k => by rw [coeff_smul, notMem_support_iff.1 k, smul_zero], size, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, norm_smul]
  · rw [coeff_monomial, if_neg fun e : α = β => k (e ▸ m)]
  · ext β
    rw [w169741]
    split_ifs with k
    · rfl
    · exact (hs F).1 h β k
  · have : Tendsto (fun t => ∑ α ∈ s, ‖(Φ t).coeff α - F.coeff α‖) l (𝓝 (∑ α ∈ s, 0)) :=
      tendsto_finset_sum _ fun α _ => tendsto_iff_norm_sub_tendsto_zero.1 (h.2.2 α)
    rw [Finset.sum_const_zero] at this
    refine this.congr' (hΦ.mono fun t ht => ?_)
    refine Eq.trans ?_ (w927875 ((hs _).1 (ht.sub hF))).symm
    simp only [coeff_sub]
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h)
    rw [← coeff_sub]
    exact w541076 _ α
  have z : ∀ t, (∀ᶠ u in 𝓝 t, (Φ u).IsHomogeneous d) → ∀ α ∉ s, HasDerivAt (fun u => (Φ u).coeff α) 0 t := fun t ht α k =>
    (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (ht.mono fun u hu => (hs _).1 hu α k)
  have h0 := h.2.self_of_nhds
  refine ⟨⟨h0, h.2, fun α => (h.1 α).continuousAt⟩, ⟨fun t => ∑ α ∈ s, deriv (fun u => (Φ u).coeff α) t • monomial α (1 : ℂ),
    ⟨fun α => ?_, .of_forall fun t => (hs _).2 fun α k => by rw [w169741, if_neg k]⟩, ?_⟩, fun η hη => ?_⟩
  · simp only [w169741]
    split_ifs
    · exact (h.1 α).deriv
    · exact analyticAt_const
  · filter_upwards [(eventually_all_finset s).2 fun α _ => (h.1 α).eventually_analyticAt, h.2.eventually_nhds] with t a b α
    rw [w169741]
    split_ifs with k
    · exact (a α k).differentiableAt.hasDerivAt
    · exact z t b α k
  have e0 : ∀ α ∉ s, η.coeff α = 0 := fun α k => (hη α).unique (z t₀ h.2 α k)
  refine ⟨(hs η).2 e0, ?_⟩
  choose C hC using fun α => v393700 (h.1 α)
  refine ⟨∑ α ∈ s, C α, ?_⟩
  filter_upwards [(eventually_all_finset s).2 fun α _ => hC α, h.2] with t a b
  rw [w927875 (s := s) fun α k => by rw [coeff_sub, coeff_sub, coeff_smul, (hs _).1 b α k, (hs _).1 h0 α k, e0 α k, smul_zero, sub_zero, sub_zero],
    Finset.sum_mul]
  refine Finset.sum_le_sum fun α k => ?_
  rw [coeff_sub, coeff_sub, coeff_smul, smul_eq_mul, ← (hη α).deriv]
  exact a α k

end w341306.w776185
