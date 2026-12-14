import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w560621

theorem v393700 (F : ℂ → ℂ) (ν : ℤ) (e : ℕ) (h1 : w038964 F ν)
    (h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F s) :
    ∃ (g : ℕ → ℂ) (C : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖s ^ (-ν) * F s - ∑ j ∈ Finset.range e, g j * s ^ j‖ ≤ C * ‖s‖ ^ e := by
  obtain ⟨c, hc⟩ := h1
  set G : ℂ → ℂ := fun s => s ^ (-ν) * F s with hG
  have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖G s‖ ≤ c ∧ DifferentiableAt ℂ G s := by
    filter_upwards [hc, h2, self_mem_nhdsWithin] with s hs hd hs0
    have w936455 : s ≠ 0 := hs0
    refine ⟨?_, ?_⟩
    · have hpos : 0 < ‖s‖ := norm_pos_iff.2 w936455
      simp only [hG, norm_mul, norm_zpow]
      calc ‖s‖ ^ (-ν) * ‖F s‖ ≤ ‖s‖ ^ (-ν) * (c * ‖s‖ ^ ν) :=
            mul_le_mul_of_nonneg_left hs (zpow_nonneg (norm_nonneg _) _)
        _ = c := by
          rw [zpow_neg]
          have : ‖s‖ ^ ν ≠ 0 := zpow_ne_zero _ hpos.ne'
          field_simp
    · exact (differentiableAt_zpow.2 (Or.inl w936455)).mul hd
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 w000881
  have hd : DifferentiableOn ℂ G (Metric.ball 0 ε \ {0}) := fun s hs =>
    (hsub ⟨hs.1, hs.2⟩).2.differentiableWithinAt
  have hb : BddAbove (norm ∘ G '' (Metric.ball 0 ε \ {0})) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (hsub ⟨hs.1, hs.2⟩).1
  have hU :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hε) hd hb
  obtain ⟨p, hp⟩ := hU.analyticAt (Metric.ball_mem_nhds 0 hε)
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow e).bound
  refine ⟨fun j => p.coeff j, C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with s hs hs0
  have w936455 : s ≠ 0 := hs0
  rw [zero_add, Function.update_of_ne w936455] at hs
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul, norm_pow, norm_norm] at hs
  simpa [hG, mul_comm] using hs

def v485831 (e : ℕ) (u : ℂ) : ℂ := u ^ ((e : ℂ)⁻¹)

def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem w078246 {e : ℕ} (he : 0 < e) (u : ℂ) : v485831 e u ^ e = u :=
  Complex.cpow_nat_inv_pow u he.ne'

theorem w538164 {e : ℕ} (he : 0 < e) (u : ℂ) : ‖v485831 e u‖ = ‖u‖ ^ ((e : ℝ)⁻¹) := by
  have h := congrArg norm (w078246 he u)
  rw [norm_pow] at h
  rw [← h, Real.pow_rpow_inv_natCast (norm_nonneg _) he.ne']

theorem w308445 {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem w259375 {n : ℕ} (hn : 0 < n) (k : ℕ) : ‖zeta n ^ k‖ = 1 := by
  rw [norm_pow, (w308445 hn).norm'_eq_one hn.ne', one_pow]

theorem w623341 {e : ℕ} (he : 0 < e) (c : ℂ) (hc : ‖c‖ = 1) :
    Tendsto (fun u => c * v485831 e u) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_mul, hc, one_mul, w538164 he]
    have hr : Tendsto (fun x : ℝ => x ^ ((e : ℝ)⁻¹)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 ((e : ℝ)⁻¹) (Or.inr (by positivity))).tendsto
      rwa [Real.zero_rpow (by positivity)] at this
    exact hr.comp (continuous_norm.tendsto' 0 0 norm_zero)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have : v485831 e u ≠ 0 := fun h => hu (by
      simp only [Set.mem_singleton_iff]; rw [← w078246 he u, h, zero_pow he.ne'])
    exact mul_ne_zero hc0 this

theorem w069276 {e : ℕ} (he : 0 < e) {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) :
    ∑ᶠ s ∈ {s : ℂ | s ^ e = u}, f s = ∑ k : Fin e, f (zeta e ^ (k : ℕ) * v485831 e u) := by
  have hζ := w308445 he
  have : NeZero e := ⟨he.ne'⟩
  have hw := w078246 he u
  have hw0 : v485831 e u ≠ 0 := fun h => hu (by rw [← hw, h, zero_pow he.ne'])
  have w181343 : {s : ℂ | s ^ e = u} =
      (fun k : Fin e => zeta e ^ (k : ℕ) * v485831 e u) '' Set.univ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range]
    constructor
    · intro hs
      have h1 : (s / v485831 e u) ^ e = 1 := by rw [div_pow, hs, hw, div_self hu]
      obtain ⟨k, hk, hk'⟩ := hζ.eq_pow_of_pow_eq_one h1
      exact ⟨⟨k, hk⟩, by simp only [hk']; field_simp⟩
    · rintro ⟨k, rfl⟩
      rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) e, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hw]
  have hinj : Set.InjOn (fun k : Fin e => zeta e ^ (k : ℕ) * v485831 e u) Set.univ := by
    intro a _ b _ hab
    have h2 : zeta e ^ (a : ℕ) = zeta e ^ (b : ℕ) := mul_right_cancel₀ hw0 hab
    exact Fin.ext (hζ.pow_inj a.2 b.2 h2)
  rw [w181343, finsum_mem_image hinj, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem small {e : ℕ} (he : 0 < e) (c : ℂ) (hc : ‖c‖ = 1) (G : ℂ → ℂ) (C : ℝ)
    (hG : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖G s‖ ≤ C * ‖s‖ ^ e) (j : ℕ) (hj : j < e) :
    Tendsto (fun u => G (c * v485831 e u) * (v485831 e u ^ j)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have h1 := (w623341 he c hc).eventually hG
  have hr := w623341 he 1 (by simp)
  have h3 := hr (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℂ) one_pos))
  have h2 : Tendsto (fun u => v485831 e u) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hr.mono_right nhdsWithin_le_nhds
  refine squeeze_zero_norm' (a := fun u => |C| * ‖v485831 e u‖) ?_ ?_
  · filter_upwards [h1, h3] with u hu hu3
    simp only [Set.mem_preimage, one_mul, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right] at hu3
    simp only [norm_mul, hc, one_mul] at hu
    have hp : 0 < ‖v485831 e u‖ ^ j := pow_pos (norm_pos_iff.2 hu3.1) _
    rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv, div_le_iff₀ hp]
    calc ‖G (c * v485831 e u)‖ ≤ C * ‖v485831 e u‖ ^ e := hu
      _ = C * ‖v485831 e u‖ ^ (e - j) * ‖v485831 e u‖ ^ j := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]
      _ ≤ |C| * ‖v485831 e u‖ * ‖v485831 e u‖ ^ j := by
          apply mul_le_mul_of_nonneg_right _ hp.le
          exact mul_le_mul (le_abs_self C)
            (pow_le_of_le_one (norm_nonneg _) hu3.2.le (by omega)) (by positivity) (abs_nonneg C)
  · have := ((continuous_norm.tendsto' 0 0 norm_zero).comp h2).const_mul |C|
    simpa using this

theorem w238378 {α : Type} (u : ℂ) (hu : u ≠ 0) (s : Finset α) (f : α → ℤ) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hu, ih]

theorem w135006 {e : ℕ} (he : 0 < e) {u : ℂ} (hu : u ≠ 0) (ν : ℤ) :
    ((∏ k : Fin e, v485831 e u ^ (k : ℕ)) * ∏ k : Fin e, (zeta e ^ (k : ℕ) * v485831 e u) ^ ν) ^ 2 =
      u ^ (2 * ν + e - 1) := by
  have hw := w078246 he u
  have hζ := w308445 he
  have hsum : (∑ k : Fin e, (k : ℕ)) * 2 = e * (e - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) e]
    exact Finset.sum_range_id_mul_two e
  have h1 : (∏ k : Fin e, v485831 e u ^ (k : ℕ)) ^ 2 = u ^ (e - 1) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, hsum, pow_mul, hw]
  have h2 : (∏ k : Fin e, (zeta e ^ (k : ℕ) * v485831 e u)) ^ 2 = u ^ 2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hw,
      Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul, hsum, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  rw [mul_pow, h1, Finset.prod_zpow, ← zpow_natCast (_ ^ ν) 2, ← zpow_mul, mul_comm ν,
    zpow_mul, zpow_natCast, h2, ← zpow_natCast u (e - 1), ← zpow_natCast u 2, ← zpow_mul,
    ← zpow_add₀ hu]
  congr 1
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 he.ne')]
  ring

theorem v044035 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (e : ι → ℕ) (ν : ι → ℤ) (F : κ → ι → ℂ → ℂ) (he : ∀ i, 0 < e i)
    (hcard : Fintype.card κ = ∑ i, e i) (g : κ → ι → ℕ → ℂ) (C : κ → ι → ℝ)
    (hT : ∀ a i, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖s ^ (-ν i) * F a i s - ∑ j ∈ Finset.range (e i), g a i j * s ^ j‖ ≤ C a i * ‖s‖ ^ e i)
    (hind : ∀ c : κ → ℂ, (∀ i, w038964 (∑ a, c a • F a i) (ν i + e i)) → c = 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun u : ℂ => (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u},
        F a i s * F b i s).det / u ^ (∑ i, (2 * ν i + e i - 1))) (𝓝[≠] 0) (𝓝 c) := by
  have w234599 : Fintype.card (Σ i, Fin (e i)) = Fintype.card κ := by simp [hcard]
  obtain ⟨σ⟩ : Nonempty ((Σ i, Fin (e i)) ≃ κ) := ⟨Fintype.equivOfCardEq w234599⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → Matrix κ (Σ i, Fin (e i)) ℂ, Φ = fun u => Matrix.of fun a x =>
      F a x.1 (zeta (e x.1) ^ (x.2 : ℕ) * v485831 (e x.1) u) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ → Matrix κ (Σ i, Fin (e i)) ℂ, Ψ = fun u => Matrix.of fun a x =>
      (zeta (e x.1) ^ (x.2 : ℕ) * v485831 (e x.1) u) ^ (-ν x.1) *
        F a x.1 (zeta (e x.1) ^ (x.2 : ℕ) * v485831 (e x.1) u) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℂ → (Σ i, Fin (e i)) → ℂ,
      d = fun u x => (zeta (e x.1) ^ (x.2 : ℕ) * v485831 (e x.1) u) ^ ν x.1 := ⟨_, rfl⟩
  obtain ⟨w601201, w188873⟩ : ∃ w601201 : ℂ → (Σ i, Fin (e i)) → ℂ,
      w601201 = fun u x => v485831 (e x.1) u ^ (x.2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨w239560, w245832⟩ : ∃ w239560 : ∀ i, Matrix (Fin (e i)) (Fin (e i)) ℂ,
      w239560 = fun i => Matrix.transpose
        (Matrix.vandermonde fun k : Fin (e i) => zeta (e i) ^ (k : ℕ)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix κ (Σ i, Fin (e i)) ℂ, A = Matrix.of fun a x => g a x.1 x.2 :=
    ⟨_, rfl⟩
  set V := Matrix.blockDiagonal' w239560 with hV
  set W := Matrix.blockDiagonal' fun i => (w239560 i)⁻¹ with hW
  obtain ⟨B, hB⟩ : ∃ B : ℂ → Matrix κ (Σ i, Fin (e i)) ℂ,
      B = fun u => Ψ u * W * Matrix.diagonal fun x => (w601201 u x)⁻¹ := ⟨_, rfl⟩
  have w406998 : ∀ i, IsUnit (w239560 i).det := by
    intro i
    rw [w245832, Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro k l w794563
    exact Fin.ext ((w308445 (he i)).pow_inj k.2 l.2 w794563)
  have hVW : V * W = 1 := by
    rw [hV, hW, ← Matrix.blockDiagonal'_mul]
    simp_rw [Matrix.mul_nonsing_inv _ (w406998 _)]
    exact Matrix.blockDiagonal'_one
  have hWV : W * V = 1 := by
    rw [hV, hW, ← Matrix.blockDiagonal'_mul]
    simp_rw [Matrix.nonsing_inv_mul _ (w406998 _)]
    exact Matrix.blockDiagonal'_one
  have w694277 : V.det ≠ 0 := by
    have h := congrArg Matrix.det hVW
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have w963865 : ∀ u : ℂ, u ≠ 0 → ∀ i, v485831 (e i) u ≠ 0 := fun u hu i h =>
    hu (by rw [← w078246 (he i) u, h, zero_pow (he i).ne'])
  have w660000 : ∀ u : ℂ, u ≠ 0 → ∀ (i : ι) (k : ℕ), zeta (e i) ^ k * v485831 (e i) u ≠ 0 :=
    fun u hu i k => mul_ne_zero (pow_ne_zero _ (by
      have := w259375 (he i) 1
      rw [pow_one] at this
      exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero))) (w963865 u hu i)
  have hM : ∀ u : ℂ, u ≠ 0 → (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u},
      F a i s * F b i s) = Φ u * Matrix.transpose (Φ u) := by
    intro u hu
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w069276 (he i) hu]
    simp [hΦ]
  have w054826 : ∀ u : ℂ, u ≠ 0 → Φ u = Ψ u * Matrix.diagonal (d u) := by
    intro u hu
    ext a ⟨i, k⟩
    rw [Matrix.mul_diagonal, hΦ, hΨ, hd]
    simp only [Matrix.of_apply]
    rw [mul_right_comm, ← zpow_add₀ (w660000 u hu i k), neg_add_cancel, zpow_zero, one_mul]
  have w156728 : ∀ u : ℂ, u ≠ 0 → Ψ u = B u * (Matrix.diagonal (w601201 u) * V) := by
    intro u hu
    have w065424 : (fun x => (w601201 u x)⁻¹ * w601201 u x) = fun _ => (1 : ℂ) := by
      funext x
      rw [w188873]
      exact inv_mul_cancel₀ (pow_ne_zero _ (w963865 u hu _))
    rw [hB]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _) V,
      Matrix.diagonal_mul_diagonal, w065424, Matrix.diagonal_one, Matrix.one_mul, hWV,
      Matrix.mul_one]
  have w030833 : ∀ (u : ℂ) (a : κ) (i : ι) (k : Fin (e i)),
      (A * (Matrix.diagonal (w601201 u) * V)) a ⟨i, k⟩ = ∑ j ∈ Finset.range (e i),
        g a i j * (zeta (e i) ^ (k : ℕ) * v485831 (e i) u) ^ j := by
    intro u a i k
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · rw [← Fin.sum_univ_eq_sum_range (fun j => g a i j * (zeta (e i) ^ (k : ℕ) *
        v485831 (e i) u) ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.diagonal_mul, hV, Matrix.blockDiagonal'_apply_eq, hA, w188873, w245832]
      simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      ring
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.diagonal_mul, hV, Matrix.blockDiagonal'_apply_ne _ _ _ hi', mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨E, hE⟩ : ∃ E : ℂ → Matrix κ (Σ i, Fin (e i)) ℂ,
      E = fun u => Ψ u - A * (Matrix.diagonal (w601201 u) * V) := ⟨_, rfl⟩
  have w748464 : ∀ (u : ℂ) (a : κ) (i : ι) (k : Fin (e i)),
      E u a ⟨i, k⟩ =
        (fun s => s ^ (-ν i) * F a i s - ∑ j ∈ Finset.range (e i), g a i j * s ^ j)
          (zeta (e i) ^ (k : ℕ) * v485831 (e i) u) := by
    intro u a i k
    rw [hE]
    simp only
    rw [Matrix.sub_apply, w030833, hΨ]
    rfl
  have w152692 : (A.submatrix id σ.symm).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc0
    apply hind c
    intro i
    have hcg : ∀ j < e i, ∑ a, c a * g a i j = 0 := by
      intro j hj
      have := congrFun hc (σ ⟨i, ⟨j, hj⟩⟩)
      simpa [Matrix.vecMul, dotProduct, hA] using this
    refine ⟨∑ a, ‖c a‖ * C a i, ?_⟩
    filter_upwards [Filter.eventually_all.2 (fun a => hT a i), self_mem_nhdsWithin]
      with s hs hs0
    have w936455 : s ≠ 0 := hs0
    have hs1 : s ^ ν i * s ^ (-ν i) = 1 := by rw [← zpow_add₀ w936455, add_neg_cancel, zpow_zero]
    have hz : ∑ a, c a * ∑ j ∈ Finset.range (e i), g a i j * s ^ j = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j hj
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hcg j (Finset.mem_range.1 hj), zero_mul]
    have key : (∑ a, c a • F a i) s = s ^ ν i * ∑ a, c a *
        (s ^ (-ν i) * F a i s - ∑ j ∈ Finset.range (e i), g a i j * s ^ j) := by
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∑ a, c a * F a i s = ∑ a, (s ^ ν i * (c a * (s ^ (-ν i) * F a i s -
          ∑ j ∈ Finset.range (e i), g a i j * s ^ j)) +
          s ^ ν i * (c a * ∑ j ∈ Finset.range (e i), g a i j * s ^ j)) :=
        Finset.sum_congr rfl fun a _ => by linear_combination (-(c a * F a i s)) * hs1
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz, mul_zero,
        add_zero]
    rw [key, norm_mul, norm_zpow, zpow_add₀ (norm_ne_zero_iff.2 w936455), zpow_natCast]
    calc ‖s‖ ^ ν i * ‖∑ a, c a * (s ^ (-ν i) * F a i s -
          ∑ j ∈ Finset.range (e i), g a i j * s ^ j)‖
        ≤ ‖s‖ ^ ν i * ∑ a, ‖c a‖ * (C a i * ‖s‖ ^ e i) := by
          apply mul_le_mul_of_nonneg_left _ (zpow_nonneg (norm_nonneg _) _)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hs a) (norm_nonneg _)
      _ = (∑ a, ‖c a‖ * C a i) * (‖s‖ ^ ν i * ‖s‖ ^ e i) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
  have hK : Tendsto (fun u => E u * W * Matrix.diagonal (fun x => (w601201 u x)⁻¹)) (𝓝[≠] 0)
      (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 ?_
    rintro ⟨i', j⟩
    simp only [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    have h0 := tendsto_finsetSum (Finset.univ : Finset (Σ i, Fin (e i))) (x := 𝓝[≠] (0 : ℂ))
      (f := fun y u => E u a y * W y ⟨i', j⟩ * (w601201 u ⟨i', j⟩)⁻¹) (a := fun _ => (0 : ℂ)) ?_
    · simpa using h0
    rintro ⟨i, k⟩ _
    by_cases h : i = i'
    · subst h
      have hs := (small (he i) _ (w259375 (he i) k) _ _ (hT a i) j j.2).mul_const
        ((w239560 i)⁻¹ k j)
      rw [zero_mul] at hs
      refine hs.congr fun u => ?_
      rw [w748464, hW, Matrix.blockDiagonal'_apply_eq, w188873]
      simp only
      ring
    · have hz : W ⟨i, k⟩ ⟨i', j⟩ = 0 := by rw [hW]; exact Matrix.blockDiagonal'_apply_ne _ _ _ h
      simp only [hz, mul_zero, zero_mul]
      exact tendsto_const_nhds
  have w903994 : Tendsto B (𝓝[≠] 0) (𝓝 A) := by
    have h1 := (tendsto_const_nhds (x := A)).add hK
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    have w065424 : (fun x => w601201 u x * (w601201 u x)⁻¹) = fun _ => (1 : ℂ) := by
      funext x
      rw [w188873]
      exact mul_inv_cancel₀ (pow_ne_zero _ (w963865 u hu' _))
    have hA1 : A * (Matrix.diagonal (w601201 u) * V) * W * Matrix.diagonal (fun x => (w601201 u x)⁻¹) =
        A := by
      calc _ = A * (Matrix.diagonal (w601201 u) * ((V * W) *
            Matrix.diagonal (fun x => (w601201 u x)⁻¹))) := by simp only [Matrix.mul_assoc]
        _ = A := by
          rw [hVW, Matrix.one_mul, Matrix.diagonal_mul_diagonal, w065424, Matrix.diagonal_one,
            Matrix.mul_one]
    rw [hE]
    simp only
    rw [Matrix.sub_mul, Matrix.sub_mul, hA1, hB]
    abel
  have w251433 : Tendsto (fun u => ((B u).submatrix id σ.symm).det) (𝓝[≠] 0)
      (𝓝 (A.submatrix id σ.symm).det) :=
    ((continuous_id.matrix_submatrix id σ.symm).matrix_det.tendsto A).comp w903994
  have w728137 : ∀ u : ℂ, u ≠ 0 → ((∏ x, w601201 u x) * ∏ x, d u x) ^ 2 =
      u ^ (∑ i, (2 * ν i + e i - 1)) := by
    intro u hu
    rw [w238378 u hu, w188873, hd]
    simp only
    rw [Fintype.prod_sigma, Fintype.prod_sigma, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => w135006 (he i) hu (ν i)
  refine ⟨(A.submatrix id σ.symm).det ^ 2 * V.det ^ 2,
    mul_ne_zero (pow_ne_zero _ w152692) (pow_ne_zero _ w694277), ?_⟩
  refine ((w251433.pow 2).mul_const (V.det ^ 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  show _ = (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u}, F a i s * F b i s).det / _
  rw [hM u hu', eq_div_iff (zpow_ne_zero _ hu'), ← w728137 u hu']
  have hP : Φ u * Matrix.transpose (Φ u) = (Φ u).submatrix id σ.symm *
      Matrix.transpose ((Φ u).submatrix id σ.symm) := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hX : (Φ u).submatrix id σ.symm = (B u).submatrix id σ.symm *
      (Matrix.diagonal (w601201 u) * V * Matrix.diagonal (d u)).submatrix σ.symm σ.symm := by
    rw [Matrix.submatrix_mul_equiv, w054826 u hu', w156728 u hu']
    simp only [Matrix.mul_assoc]
  rw [hP, Matrix.det_mul, Matrix.det_transpose, hX, Matrix.det_mul,
    Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal]
  ring

end w560621

theorem w560621 : w000456 := by
  intro ι κ _ _ _ e ν F he hcard hF hind
  classical
  choose g C hT using fun a i => w560621.v393700 (F a i) (ν i) (e i)
    (hF a i).1 (hF a i).2
  exact w560621.v044035 e ν F he hcard g C hT hind

end w439130.w705092.v028199
