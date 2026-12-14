import P.M66415

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Core
open w772194 (v506607)

section Polynomial
variable {n : ℕ}

private lemma w219907 {μ : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (hq : q ∈ Ideal.span (range MvPolynomial.X) ^ μ) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : v506607 n), ‖MvPolynomial.eval y q‖ ≤ C * ‖y‖ ^ μ := by
  classical
  rw [show Ideal.span (range MvPolynomial.X) = MvPolynomial.idealOfVars (Fin n) ℂ from rfl,
    MvPolynomial.mem_pow_idealOfVars_iff] at hq
  refine ⟨∑ d ∈ q.support, ‖q.coeff d‖, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : v506607 n) one_pos] with y hy
  rw [mem_closedBall_zero_iff] at hy
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖y i ^ d i‖ = ∏ i, ‖y i‖ ^ d i := by simp only [norm_pow]
    _ ≤ ∏ i, ‖y‖ ^ d i := by
        gcongr with i
        exact norm_le_pi_norm y i
    _ = ‖y‖ ^ d.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ ‖y‖ ^ μ := pow_le_pow_of_le_one (norm_nonneg _) hy (hq d hd)

private lemma w966625 {k : ℕ} (M : ContinuousMultilinearMap ℂ (fun _ : Fin k => v506607 n) ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ y, MvPolynomial.eval y q = M fun _ => y := by
  classical
  refine ⟨∑ r : Fin k → Fin n, MvPolynomial.C (M fun j => Pi.single (r j) 1) * ∏ j, MvPolynomial.X (r j),
    fun y => ?_⟩
  have hy : (fun _ : Fin k => y) = fun _ => ∑ i, y i • (Pi.single i 1 : v506607 n) := by
    funext _
    ext l
    simp [Pi.single_apply]
  rw [hy, M.map_sum (fun _ i => y i • (Pi.single i 1 : v506607 n))]
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [M.map_smul_univ (fun j => y (r j)) (fun j => Pi.single (r j) 1), smul_eq_mul, mul_comm]

private lemma w043837 (p : FormalMultilinearSeries ℂ (v506607 n) ℂ) (μ : ℕ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ y, MvPolynomial.eval y q = p.partialSum μ y := by
  choose Q hQ using fun k => w966625 (p k)
  exact ⟨∑ k ∈ Finset.range μ, Q k, fun y => by simp [FormalMultilinearSeries.partialSum, map_sum, hQ]⟩

private lemma w081417 {g : v506607 n → ℂ} {ξ : v506607 n} (hg : AnalyticAt ℂ g ξ) (μ : ℕ) :
    ∃ (q : MvPolynomial (Fin n) ℂ) (C : ℝ),
      ∀ᶠ y in 𝓝 (0 : v506607 n), ‖g (ξ + y) - MvPolynomial.eval y q‖ ≤ C * ‖y‖ ^ μ := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := w043837 p μ
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow μ).bound
  exact ⟨q, C, hC.mono fun y hy => by simpa [hq] using hy⟩


private lemma w978363 (μ : ℕ) (c : ℕ → ℂ) {C : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), ‖∑ k ∈ Finset.range μ, c k * t ^ k‖ ≤ C * ‖t‖ ^ μ) :
    ∀ k < μ, c k = 0 := by
  induction μ generalizing C with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with t ht
      simpa using ht
    have w800715 : ∀ k < m, c k = 0 := by
      refine ih (C := |C| + ‖c m‖) ?_
      filter_upwards [h, h1] with t ht w038255
      rw [Finset.sum_range_succ] at ht
      have hm : ‖t‖ ^ (m + 1) ≤ ‖t‖ ^ m := pow_le_pow_of_le_one (norm_nonneg _) w038255 (Nat.le_succ m)
      have hC : C * ‖t‖ ^ (m + 1) ≤ |C| * ‖t‖ ^ m :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hm (abs_nonneg C))
      calc ‖∑ k ∈ Finset.range m, c k * t ^ k‖
          = ‖(∑ k ∈ Finset.range m, c k * t ^ k + c m * t ^ m) - c m * t ^ m‖ := by
            rw [add_sub_cancel_right]
        _ ≤ ‖∑ k ∈ Finset.range m, c k * t ^ k + c m * t ^ m‖ + ‖c m * t ^ m‖ := norm_sub_le _ _
        _ ≤ C * ‖t‖ ^ (m + 1) + ‖c m‖ * ‖t‖ ^ m := by
            rw [norm_mul, norm_pow]
            exact add_le_add ht le_rfl
        _ ≤ |C| * ‖t‖ ^ m + ‖c m‖ * ‖t‖ ^ m := add_le_add hC le_rfl
        _ = (|C| + ‖c m‖) * ‖t‖ ^ m := by ring
    have htop : c m = 0 := by
      have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖c m‖ * ‖t‖ ^ m ≤ C * ‖t‖ ^ (m + 1) := by
        filter_upwards [h] with t ht
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
          rw [w800715 k (Finset.mem_range.1 hk), zero_mul], zero_add, norm_mul, norm_pow] at ht
        exact ht
      have hε : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) := Complex.continuous_ofReal.tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖c m‖ ≤ C * ε := by
        filter_upwards [hε.eventually h2, self_mem_nhdsWithin] with ε hε hpos
        have w842435 : (0 : ℝ) < ε := hpos
        rw [Complex.norm_real, Real.norm_of_nonneg w842435.le] at hε
        have w582384 : 0 < ε ^ m := pow_pos w842435 m
        have : ‖c m‖ * ε ^ m ≤ (C * ε) * ε ^ m := by
          calc ‖c m‖ * ε ^ m ≤ C * ε ^ (m + 1) := hε
            _ = (C * ε) * ε ^ m := by ring
        exact le_of_mul_le_mul_right this w582384
      have h4 : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 (C * 0)) := (continuous_const.mul continuous_id).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      exact norm_le_zero_iff.1 (ge_of_tendsto h4 h3)
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact w800715 k hk
    · exact htop

private lemma w310208 {φ : MvPolynomial (Fin n) ℂ} {k : ℕ} (hφ : φ.IsHomogeneous k)
    (t : ℂ) (v : v506607 n) : MvPolynomial.eval (t • v) φ = t ^ k * MvPolynomial.eval v φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = k := by
    exact (hφ.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [w795580]
  ring

private lemma w933351 {μ : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (h : ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : v506607 n), ‖MvPolynomial.eval y q‖ ≤ C * ‖y‖ ^ μ) :
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ := by
  obtain ⟨C, hC⟩ := h
  set N := max μ (q.totalDegree + 1) with hN
  have hsum : ∀ y, MvPolynomial.eval y q =
      ∑ k ∈ Finset.range N, MvPolynomial.eval y (MvPolynomial.homogeneousComponent k q) := by
    intro y
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
    rw [map_sum]
    refine Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _)) fun k _ hk => ?_
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by simp at hk; omega), map_zero]
  have w579418 : ∀ k < μ, MvPolynomial.homogeneousComponent k q = 0 := by
    intro k hk
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    set c : ℕ → ℂ := fun j => MvPolynomial.eval v (MvPolynomial.homogeneousComponent j q) with hc
    have w815496 : ∀ t : ℂ, MvPolynomial.eval (t • v) q = ∑ j ∈ Finset.range N, c j * t ^ j := by
      intro t
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w310208 (MvPolynomial.homogeneousComponent_isHomogeneous j q), hc, mul_comm]
    have w889844 : μ ≤ N := le_max_left _ _
    have w573381 : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 ((0 : ℂ) • v)) := (continuous_id.smul continuous_const).tendsto 0
      simpa using this
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with t ht
      simpa using ht
    set T : ℝ := ∑ j ∈ Finset.Ico μ N, ‖c j‖
    refine w978363 μ c (C := C * ‖v‖ ^ μ + T) ?_ k hk
    filter_upwards [w573381.eventually hC, h1] with t ht w038255
    rw [w815496, norm_smul, mul_pow, ← Finset.sum_range_add_sum_Ico _ w889844] at ht
    have htail : ‖∑ j ∈ Finset.Ico μ N, c j * t ^ j‖ ≤ T * ‖t‖ ^ μ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg _) w038255 (Finset.mem_Ico.1 hj).1) (norm_nonneg _)
    calc ‖∑ j ∈ Finset.range μ, c j * t ^ j‖
        = ‖(∑ j ∈ Finset.range μ, c j * t ^ j + ∑ j ∈ Finset.Ico μ N, c j * t ^ j) -
            ∑ j ∈ Finset.Ico μ N, c j * t ^ j‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖∑ j ∈ Finset.range μ, c j * t ^ j + ∑ j ∈ Finset.Ico μ N, c j * t ^ j‖ +
            ‖∑ j ∈ Finset.Ico μ N, c j * t ^ j‖ := norm_sub_le _ _
      _ ≤ C * (‖t‖ ^ μ * ‖v‖ ^ μ) + T * ‖t‖ ^ μ := add_le_add ht htail
      _ = (C * ‖v‖ ^ μ + T) * ‖t‖ ^ μ := by ring
  refine (MvPolynomial.mem_pow_idealOfVars_iff' μ q).2 fun d hd => ?_
  have := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff d) (w579418 d.degree hd)
  simpa [MvPolynomial.coeff_homogeneousComponent] using this


private def w315318 {n : ℕ} (s : Multiset (Fin (n + 1))) : Fin n →₀ ℕ :=
  Multiset.toFinsupp (s.filterMap fun i : Fin (n + 1) => if h : (i : ℕ) < n then some ⟨i, h⟩ else none)

private lemma w383609 (n μ : ℕ) :
    ∃ D : Fin ((μ + n - 1).choose n) → (Fin n →₀ ℕ), ∀ d : Fin n →₀ ℕ, d.degree < μ → ∃ i, D i = d := by
  classical
  rcases μ with _ | m
  · exact ⟨fun _ => 0, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
  have hcard : Fintype.card (Sym (Fin (n + 1)) m) = (m + 1 + n - 1).choose n := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    have h1 : n + 1 + m - 1 = n + m := by omega
    have h2 : m + 1 + n - 1 = m + n := by omega
    rw [h1, h2, add_comm n m, Nat.choose_symm_add]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => w315318 (e i).1, fun d hd => ?_⟩
  have w795580 : Multiset.card (Finsupp.toMultiset d) = d.degree := by
    rw [Finsupp.card_toMultiset]
    rfl
  let s : Sym (Fin (n + 1)) m := ⟨(Finsupp.toMultiset d).map Fin.castSucc +
    Multiset.replicate (m - d.degree) (Fin.last n), by
      rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, w795580]
      omega⟩
  refine ⟨e.symm s, ?_⟩
  show w315318 (e (e.symm s)).1 = d
  rw [Equiv.apply_symm_apply]
  simp only [w315318, s, Multiset.filterMap_add, Multiset.filterMap_map]
  have h1 : ((fun i : Fin (n + 1) => if h : (i : ℕ) < n then some (⟨i, h⟩ : Fin n) else none) ∘ Fin.castSucc) =
      some := by
    funext i
    simp
  have h2 : (Multiset.replicate (m - d.degree) (Fin.last n)).filterMap
      (fun i : Fin (n + 1) => if h : (i : ℕ) < n then some (⟨i, h⟩ : Fin n) else none) = 0 := by
    induction m - d.degree with
    | zero => simp
    | succ k ih => simp [Multiset.replicate_succ, ih]
  rw [h1, h2, Multiset.filterMap_some, add_zero, Finsupp.toMultiset_toFinsupp]

end Polynomial

section w166840
variable {X : Type} [TopologicalSpace X] {n : ℕ} (U : w166840 X n)

private lemma w102100 {f g : X → ℂ} {x : X} {μ : ℕ} (hf : U.w593040 f x μ)
    (hg : U.w593040 g x μ) : U.w593040 (f + g) x μ := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, (hC.and hD).mono fun z h => ?_⟩
  calc ‖(f + g) z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h.1 h.2

private lemma w257016 (c : ℂ) {f : X → ℂ} {x : X} {μ : ℕ} (hf : U.w593040 f x μ) :
    U.w593040 (c • f) x μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖c‖ * C, hC.mono fun z h => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg c)

private lemma w772657 {f g : X → ℂ} {x : X} {μ : ℕ} (hf : U.w593040 f x μ) (h : ∀ z, f z = g z) :
    U.w593040 g x μ := by
  rwa [← funext h]

private lemma w349730 {f g : X → ℂ} {x : X} {μ : ℕ} (hf : U.w593040 f x μ)
    (hg : U.w593040 g x μ) : U.w593040 (f - g) x μ :=
  w772657 U (w102100 U hf (w257016 U (-1) hg)) fun z => by simp [sub_eq_add_neg]

private lemma w931817 (hL : w742713) (hU : U.w169128) {x : X} (hx : x ∈ U.Ω) :
    ∃ O σ, U.w166675 O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
  have h0 : U.w750543 fun _ => (0 : ℂ) := fun O σ _ => differentiableOn_const 0
  obtain ⟨O, σ, hs, w538510, w507174, -⟩ := ((hL n X U hU).2.2.2.2.1 _).1 h0 x hx
  exact ⟨O, σ, hs, w538510, w507174⟩

private lemma w195662 {x : X} {O : Set (v506607 n)} {σ : v506607 n → X} (hs : U.w166675 O σ)
    (w538510 : U.p x ∈ O) (w507174 : σ (U.p x) = x) :
    (∀ᶠ y in 𝓝 (0 : v506607 n), U.p x + y ∈ O) ∧ Tendsto (fun y : v506607 n => σ (U.p x + y)) (𝓝 0) (𝓝[U.Ω] x) := by
  have ht : Tendsto (fun y : v506607 n => U.p x + y) (𝓝 0) (𝓝 (U.p x)) := by
    exact (continuous_const.add continuous_id).tendsto' (0 : v506607 n) (U.p x) (by simp)
  have hO : ∀ᶠ y in 𝓝 (0 : v506607 n), U.p x + y ∈ O := ht.eventually (hs.1.mem_nhds w538510)
  refine ⟨hO, tendsto_nhdsWithin_iff.2 ⟨?_, hO.mono fun y hy => (hs.2.2 _ hy).1⟩⟩
  have hc : ContinuousAt σ (U.p x) := hs.2.1.continuousAt (hs.1.mem_nhds w538510)
  have h := hc.tendsto.comp ht
  rw [w507174] at h
  exact h

private lemma w636634 (hL : w742713) (hU : U.w169128) {x : X} (hx : x ∈ U.Ω) {O : Set (v506607 n)}
    {σ : v506607 n → X} (hs : U.w166675 O σ) (w538510 : U.p x ∈ O) (w507174 : σ (U.p x) = x) (μ : ℕ) (g : v506607 n → ℂ) :
    U.w593040 (fun z => g (U.p z - U.p x)) x μ ↔ ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : v506607 n), ‖g y‖ ≤ C * ‖y‖ ^ μ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    obtain ⟨hO, hσ⟩ := w195662 U hs w538510 w507174
    filter_upwards [hσ.eventually hC, hO] with y hy w598112
    have hp : U.p (σ (U.p x + y)) = U.p x + y := (hs.2.2 _ w598112).2
    simpa [hp] using hy
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    have ht : Tendsto (fun z => U.p z - U.p x) (𝓝[U.Ω] x) (𝓝 0) := by
      simpa using (((hL n X U hU).1 x hx).tendsto).sub_const (U.p x)
    exact ht.eventually hC

end w166840

section w090445
variable {X : Type} [TopologicalSpace X] {n : ℕ} (U : w166840 X n)

private lemma w813070 (hL : v602443) (hU : U.w169128) {x : X} (hx : x ∈ U.Ω) {O : Set (v506607 n)}
    {σ : v506607 n → X} (hs : U.w166675 O σ) (w538510 : U.p x ∈ O) (w507174 : σ (U.p x) = x) (μ : ℕ) (f : X → ℂ)
    (hf : U.w750543 f) : ∃ q : MvPolynomial (Fin n) ℂ,
      U.w593040 (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ := by
  have han : AnalyticAt ℂ (f ∘ σ) (U.p x) :=
    ((hL.w519636.w357069 n O hs.1).1 (f ∘ σ) (hf O σ hs)).1 _ w538510
  obtain ⟨q, C, hC⟩ := w081417 han μ
  refine ⟨q, C, ?_⟩
  have ht : Tendsto (fun z => U.p z - U.p x) (𝓝[U.Ω] x) (𝓝 0) := by
    simpa using (((hL.w793227 n X U hU).1 x hx).tendsto).sub_const (U.p x)
  have hσ : ∀ᶠ z in 𝓝[U.Ω] x, σ (U.p z) = z := by
    have := (hL.w793227 n X U hU).2.2.2.1 O σ hs (U.p x) w538510
    rwa [w507174] at this
  filter_upwards [ht.eventually hC, hσ] with z hz w305231
  simpa [w305231] using hz

private lemma w707558 {x : X} {μ : ℕ}
    (h1 : ∀ f, U.w750543 f → ∃ q : MvPolynomial (Fin n) ℂ,
      U.w593040 (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ)
    (h2 : ∀ q : MvPolynomial (Fin n) ℂ, U.w593040 (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
      q ∈ Ideal.span (range MvPolynomial.X) ^ μ)
    (A : Submodule ℂ (X → ℂ)) (hA : ∀ f ∈ A, U.w750543 f) :
    ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → U.w593040 f.1 x μ := by
  classical
  choose Q hQ using fun f : A => h1 f.1 (hA f.1 f.2)
  obtain ⟨D, hD⟩ := w383609 n μ
  have hcoeff : ∀ q : MvPolynomial (Fin n) ℂ, U.w593040 (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ →
      ∀ d : Fin n →₀ ℕ, d.degree < μ → q.coeff d = 0 := fun q hq d hd =>
    (MvPolynomial.mem_pow_idealOfVars_iff' μ q).1 ((h2 q).1 hq) d hd
  have w081924 : ∀ (f g : A) (d : Fin n →₀ ℕ), d.degree < μ →
      (Q (f + g)).coeff d = (Q f).coeff d + (Q g).coeff d := by
    intro f g d hd
    have := hcoeff (Q (f + g) - Q f - Q g) ?_ d hd
    · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, sub_sub, sub_eq_zero] at this
      exact this
    refine w772657 U (w349730 U (w102100 U (hQ f) (hQ g)) (hQ (f + g))) fun z => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Submodule.coe_add, map_sub]
    ring
  have w239453 : ∀ (c : ℂ) (f : A) (d : Fin n →₀ ℕ), d.degree < μ → (Q (c • f)).coeff d = c * (Q f).coeff d := by
    intro c f d hd
    have := hcoeff (Q (c • f) - c • Q f) ?_ d hd
    · rwa [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, sub_eq_zero, smul_eq_mul] at this
    refine w772657 U (w349730 U (w257016 U c (hQ f)) (hQ (c • f))) fun z => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, Submodule.coe_smul, smul_eq_mul, map_sub, MvPolynomial.smul_eval]
    ring
  let l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ) :=
    { toFun := fun f i => if (D i).degree < μ then (Q f).coeff (D i) else 0
      map_add' := fun f g => by
        funext i
        simp only [Pi.add_apply]
        split_ifs with h
        · exact w081924 f g _ h
        · simp
      map_smul' := fun c f => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with h
        · exact w239453 c f _ h
        · simp }
  refine ⟨l, fun f hf => ?_⟩
  have w800715 : Q f ∈ Ideal.span (range MvPolynomial.X) ^ μ := by
    refine (MvPolynomial.mem_pow_idealOfVars_iff' μ (Q f)).2 fun d hd => ?_
    obtain ⟨i, rfl⟩ := hD d hd
    have := congrFun hf i
    simpa [l, hd] using this
  exact w772657 U (w102100 U (hQ f) ((h2 _).2 w800715)) fun z => by simp

end w090445

theorem w418845 : w491069 := by
  intro hL n μ X _ U hU x hx
  obtain ⟨O, σ, hs, w538510, w507174⟩ := w931817 U hL.w793227 hU hx
  have h1 := w813070 U hL hU hx hs w538510 w507174 μ
  have h2 : ∀ q : MvPolynomial (Fin n) ℂ, U.w593040 (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
      q ∈ Ideal.span (range MvPolynomial.X) ^ μ := fun q =>
    (w636634 U hL.w793227 hU hx hs w538510 w507174 μ fun y => MvPolynomial.eval y q).trans
      ⟨w933351, w219907⟩
  exact ⟨h1, h2, w707558 U h1 h2⟩

end w439130.w705092.Core
