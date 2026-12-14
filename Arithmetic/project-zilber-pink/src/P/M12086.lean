import Mathlib

set_option autoImplicit false

noncomputable section
namespace w581521.N.w952240
open Filter Topology Matrix

theorem w692204 (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ) : ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
    (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
      (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
      (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop) := by
  classical
  have fin : {m : ι → ℤ | ∑ i, |m i| ≤ 4}.Finite := (Set.Finite.pi' fun _ => Set.finite_Icc (-4 : ℤ) 4).subset
    fun m h i => abs_le.1 ((Finset.single_le_sum (fun i _ => abs_nonneg (m i)) (Finset.mem_univ i)).trans h)
  let B := {m : ι → ℤ // ∑ i, |m i| ≤ 4 ∧ ∃ C : ℝ, ∀ᶠ y in (𝒰 : Filter A), |∑ i, m i * l y i| ≤ C}
  haveI : Finite B := (fin.subset fun m h => h.1).to_subtype
  cases nonempty_fintype B
  let β : Matrix B ι ℚ := Matrix.of fun m i => m.1 i
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix ι B ℚ, β * σ * β = β := by
    obtain ⟨s, hs⟩ := β.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
    obtain ⟨t, ht⟩ := LinearMap.exists_extend s
    refine ⟨LinearMap.toMatrix' t, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
    have h1 : t (β *ᵥ x) = s ⟨β *ᵥ x, x, rfl⟩ := LinearMap.congr_fun ht ⟨β *ᵥ x, x, rfl⟩
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, Matrix.toLin'_apply, h1]
    exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨β *ᵥ x, x, rfl⟩)
  let π : (ι → ℝ) → ι → ℝ := fun x => (1 - σ * β).map (Rat.castHom ℝ) *ᵥ x
  have p0 : ∀ (m : B) x, ∑ i, m.1 i * π x i = 0 := fun m x => by
    have : β.map (Rat.castHom ℝ) *ᵥ π x = 0 := by
      rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hσ, sub_self,
        Matrix.map_zero _ (map_zero _), zero_mulVec]
    simpa [β, mulVec, dotProduct] using congrFun this m
  choose c hc using fun m : B => m.2.2
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∑ m, |(σ i m : ℝ)| * c m).bddAbove
  have w305471 : ∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - π (l y) i| ≤ C := (eventually_all.2 hc).mono fun y h i => by
    have : l y i - π (l y) i = ∑ m, (σ i m : ℝ) * ∑ j, m.1 j * l y j := by
      simp only [π, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_mulVec, one_mulVec,
        Pi.sub_apply, sub_sub_cancel, Matrix.map_mul, ← mulVec_mulVec]
      simp [β, mulVec, dotProduct]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans (hC ⟨i, rfl⟩))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h m) (abs_nonneg _)
  let T := {m : ι → ℤ | ∑ i, |m i| ≤ 4 ∧ Tendsto (fun y => ∑ i, m i * π (l y) i) (𝒰 : Filter A) atTop}
  have w298886 : T.Finite := fin.subset fun m h => h.1
  have w881442 : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 → (∀ x, ∑ i, m i * π x i = 0) ∨ m ∈ T ∨ -m ∈ T := fun m h => by
    by_contra k
    simp only [not_or, T, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg, h, true_and, tendsto_atTop, not_forall,
      ← Ultrafilter.eventually_not, not_le, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at k
    obtain ⟨⟨x, w456038⟩, ⟨b, w475049⟩, b', w303567⟩ := k
    refine w456038 (p0 ⟨m, h, max b b' + ∑ i, |(m i : ℝ)| * C, ?_⟩ x)
    filter_upwards [w305471, w475049, w303567] with y a1 a2 a3
    have e : ∑ i, m i * l y i = ∑ i, m i * π (l y) i + ∑ i, m i * (l y i - π (l y) i) := by
      simp [mul_sub]
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (abs_le'.2 ⟨le_max_of_le_left a2.le, le_max_of_le_right a3.le⟩)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (a1 i) (abs_nonneg _)
  obtain ⟨y, hy⟩ := ((eventually_all_finite w298886).2 fun m h => h.2.eventually_gt_atTop 0).exists
  obtain ⟨q, hq⟩ := (DenseRange.piMap fun _ : ι => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (w298886.isOpen_biInter fun m _ => isOpen_lt continuous_const
      (show Continuous fun x => ∑ i, m i * π x i by fun_prop)) ⟨l y, Set.mem_iInter₂.2 hy⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) ((1 - σ * β) *ᵥ q)
  choose a ha using hd
  have d0 : (0 : ℝ) < (d : ℤ) := by exact_mod_cast d.2
  have w986238 : ∀ m : ι → ℤ, ((∑ i, m i * a i : ℤ) : ℝ) = (d : ℤ) * ∑ i, m i * π (fun i => q i) i := fun m => by
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (Rat.castHom ℝ) (ha i)
    rw [zsmul_eq_mul, map_mul, RingHom.map_mulVec] at this
    simp only [eq_intCast, map_intCast] at this
    rw [Int.cast_mul, this, mul_left_comm]
    rfl
  have w603763 : ∀ m ∈ T, 0 < ∑ i, m i * a i := fun m h => by
    have := mul_pos d0 (Set.mem_iInter₂.1 hq m h)
    exact_mod_cast this.trans_eq (w986238 m).symm
  refine ⟨a, fun y => π (l y), C, w305471, fun m h => ?_⟩
  rcases w881442 m h with k | k | k
  · refine ⟨fun _ _ => k _, fun z => absurd (w986238 m) ?_⟩
    rw [k, mul_zero]
    exact_mod_cast z.ne'
  · exact ⟨fun z => absurd z (w603763 m k).ne', fun _ => k.2⟩
  · have := w603763 _ k
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at this
    exact ⟨fun z => by omega, fun z => by omega⟩

end w581521.N.w952240
