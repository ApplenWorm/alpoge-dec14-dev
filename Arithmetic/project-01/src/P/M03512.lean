module

public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w439130.w611278.Dual IntermediateField
open scoped NNReal

namespace w636846

theorem w700991 {K : Type} [Field K] (v : Valuation K ℝ≥0) {ι : Type} {s : Finset ι} {t : ι → K}
    (hs : ∑ i ∈ s, t i = 0) (w713276 : ∃ i ∈ s, t i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) ∧ t i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, w075586⟩ := w713276
  obtain ⟨k, hk, w364776⟩ := Finset.exists_max_image s (fun i => v (t i)) ⟨i₀, hi₀⟩
  have w532320 : t k ≠ 0 := by
    intro h0
    have h := w364776 i₀ hi₀
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
    exact w075586 h
  have w220781 : ∑ i ∈ s.erase k, t i = -t k := by
    rw [← Finset.add_sum_erase s t hk] at hs
    linear_combination hs
  have w421475 : (s.erase k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at w220781
    exact w532320 (neg_eq_zero.mp w220781.symm)
  obtain ⟨j, hj, w848892⟩ := Finset.exists_max_image (s.erase k) (fun i => v (t i)) w421475
  have hle : v (t k) ≤ v (t j) := by
    have h := v.map_sum_le (s := s.erase k) (f := t) (g := v (t j)) w848892
    rwa [w220781, Valuation.map_neg] at h
  exact ⟨k, hk, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm,
    le_antisymm hle (w364776 j (Finset.mem_of_mem_erase hj)), w532320⟩

variable [Algebra w687479 ℂ]

theorem w541597 (J : Type) [Finite J] : ∃ T : J → ℂ, AlgebraicIndependent w687479 T := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis'.{0} w687479 ℂ
  have hQ : Cardinal.mk w687479 ≤ Cardinal.aleph0 := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ w687479
  have : Infinite ι := by
    by_contra hι
    have : Finite ι := not_infinite_iff_finite.mp hι
    have hC : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have : Algebra.IsAlgebraic w687479 ℂ := hx.isEmpty_iff_isAlgebraic.mp hι
        exact (Algebra.IsAlgebraic.cardinalMk_le_max w687479 ℂ).trans (max_le hQ le_rfl)
      · have h := hx.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at h
        rw [h]
        exact max_le (max_le hQ Cardinal.mk_le_aleph0) le_rfl
    rw [Cardinal.mk_complex] at hC
    exact absurd hC (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨x ∘ (Infinite.natEmbedding ι ∘ Fin.val ∘ e),
    hx.1.comp _ ((Infinite.natEmbedding ι).injective.comp (Fin.val_injective.comp e.injective))⟩

theorem v145570 (k : w997902) (extend : w136300) (s : w267866) (n : ℕ) :
    ∃ (w : Valuation ℂ ℝ≥0) (T : Fin n → ℂ), w040142 s w T := by
  obtain ⟨T₀, hT₀⟩ := w541597 (Fin n)
  let F := adjoin w687479 (Set.range T₀)
  let T : Fin n → F := fun i => ⟨T₀ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hT : AlgebraicIndependent w687479 T := AlgebraicIndependent.of_comp F.val hT₀
  have htop : adjoin w687479 (Set.range T) = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, ← Set.range_comp]
    ext x
    rw [mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  obtain ⟨v, w573381⟩ := k.w661326 w687479 F n T s.v hT htop
  obtain ⟨w, hw⟩ := extend F (algebraMap F ℂ) v
  refine ⟨w, T₀, fun P => ?_⟩
  have hP : MvPolynomial.aeval T₀ P = algebraMap F ℂ (MvPolynomial.aeval T P) := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [hP, hw, w573381]

variable {s : w267866} {w : Valuation ℂ ℝ≥0}

theorem w903162 {n : ℕ} {T : Fin n → ℂ} (h : w040142 s w T) {J : Type} (e : J ≃ Fin n) :
    w040142 s w (T ∘ e) := by
  classical
  intro P
  rw [← MvPolynomial.aeval_rename, h, MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp [MvPolynomial.coeff_rename_mapDomain _ e.injective]

variable {J : Type} {T : J → ℂ}

theorem w331018 (h : w040142 s w T) (P : MvPolynomial J w687479) : ∃ c, w (MvPolynomial.aeval T P) = s.v c := by
  rw [h]
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · exact ⟨0, by simp [hP]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hP fun d => s.v (P.coeff d)
    exact ⟨_, hd⟩

theorem w425419 (h : w040142 s w T) {x : ℂ} (hx : x ∈ adjoin w687479 (Set.range T)) : ∃ c, w x = s.v c := by
  obtain ⟨r, hr, q, hq, rfl⟩ := mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  obtain ⟨a, ha⟩ := w331018 h P
  obtain ⟨b, hb⟩ := w331018 h Q
  exact ⟨a / b, by rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

theorem w851455 (h : w040142 s w T) {y : ℂ} (hy : w779523 T y) : ∃ c, w y = s.v c := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨p, hp0, hpy⟩ := hy
  let t : ℕ → ℂ := fun i => (p.coeff i : ℂ) * y ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), t i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpy
    simpa [t, Algebra.smul_def] using hpy
  have w713276 : ∃ i ∈ Finset.range (p.natDegree + 1), t i ≠ 0 :=
    ⟨p.natDegree, by simp, mul_ne_zero (by simpa using hp0) (pow_ne_zero _ hy0)⟩
  obtain ⟨i, -, j, -, hij, heq, hti⟩ := w700991 w hsum w713276
  have w271128 : t j ≠ 0 := by
    rw [← (map_ne_zero w), ← heq, map_ne_zero]
    exact hti
  have hwy : w y ≠ 0 := by rwa [map_ne_zero]
  have key : ∀ i j, i < j → w (t i) = w (t j) → t j ≠ 0 → ∃ c, w y = s.v c := by
    intro i j hlt heq w271128
    have w128235 : (p.coeff j : ℂ) ≠ 0 := left_ne_zero_of_mul w271128
    obtain ⟨a, ha⟩ := w425419 h (p.coeff i).2
    obtain ⟨b, hb⟩ := w425419 h (p.coeff j).2
    have w055743 : s.v b ≠ 0 := by rw [← hb, map_ne_zero]; exact w128235
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have e1 : s.v a = s.v b * w y ^ (m + 1) := by
      have h2 : s.v a * w y ^ i = s.v b * w y ^ (m + 1) * w y ^ i := by
        simp only [t, map_mul, map_pow, ha, hb] at heq
        rw [heq]
        ring
      exact mul_right_cancel₀ (pow_ne_zero _ hwy) h2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.pos_of_ne_zero hm)
    refine ⟨r, (pow_left_inj₀ zero_le zero_le hm).mp ?_⟩
    rw [← map_pow s.v, hr, map_div₀, e1, mul_div_cancel_left₀ _ w055743]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt heq w271128
  · exact key j i hlt heq.symm hti

theorem w188392 (h : w040142 s w T) : AlgebraicIndependent w687479 T := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra w713276
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp w713276
  have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.mpr hd)
  rw [← h, hP, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hle
  exact hd hle

theorem v728586 (h : w040142 s w T) (c : w687479) : w (algebraMap w687479 ℂ c) = s.v c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have h1 := h (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h1
  rw [h1]
  simp [MvPolynomial.support_C, hc]

end w636846

theorem w636846.w198721 (s : w267866) {c : w687479} (hc : IsIntegral ℤ c) : s.v c ≤ 1 :=
  (Valuation.integer.integers s.v).mem_of_integral (hc.tower_top (A := s.v.integer))

theorem w647446 : w997902 → w136300 → w941874 := by
  intro k extend _ s J _
  refine ⟨?_, fun w T h => ⟨w636846.w188392 h, w636846.v728586 h,
    fun c hc => w636846.w198721 s hc, fun y hy => w636846.w851455 h hy⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨w, T, hT⟩ := w636846.v145570 k extend s n
  exact ⟨w, T ∘ e, w636846.w903162 hT e⟩

end w439130.w611278.v274497
