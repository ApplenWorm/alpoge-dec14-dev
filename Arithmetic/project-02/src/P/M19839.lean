module
public import P.M65004
public import P.M13569

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [IsScalarTower F K L] [Algebra.IsPushout F K k L] in
private theorem w199197 (π : k →ₗ[F] F) (p : k[X]) : ∃ q : F[X], ∀ i, q.coeff i = π (p.coeff i) := by
  classical
  refine ⟨∑ i ∈ p.support, monomial i (π (p.coeff i)), fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, map_zero]

omit [Algebra F L] [IsScalarTower F k L] [IsScalarTower F K L] [Algebra.IsPushout F K k L] in
private theorem w404035 {π : k →ₗ[F] F} {ρ : L →ₗ[K] K}
    (hρ : ∀ c : k, ρ (algebraMap k L c) = algebraMap F K (π c)) (p : k[X]) (q : F[X])
    (hq : ∀ i, q.coeff i = π (p.coeff i)) (x u : K) :
    ρ (aeval (algebraMap K L x) p * algebraMap K L u) = aeval x q * u := by
  have w795580 : q.natDegree < p.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    rw [hq, coeff_eq_zero_of_natDegree_lt hN, map_zero]
  rw [aeval_eq_sum_range' (Nat.lt_succ_self _), aeval_eq_sum_range' w795580, Finset.sum_mul, Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq, Algebra.smul_def, Algebra.smul_def, mul_assoc, mul_assoc, ← map_pow, ← map_mul, mul_comm,
    ← Algebra.smul_def, LinearMap.map_smul, hρ, smul_eq_mul, mul_comm]

variable (F) in
theorem w012146.v028541 [w523590 k L] (h : R.w012146 (algebraMap K L x) fun j => algebraMap K L (y j))
    (f : K) : ∃ (B : F[X]) (c : ι → F[X]), B ≠ 0 ∧ aeval x B * f = ∑ j, aeval x (c j) * y j := by
  classical
  set w229205 := algebraMap K L x
  have hmem : algebraMap K L f ∈ Submodule.span k⟮w229205⟯ (Set.range fun j => algebraMap K L (y j)) := by
    rw [h.w455334]
    trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  have w762077 : ∀ j, ∃ r s : k[X], s ≠ 0 ∧ aeval w229205 s * (a j : L) = aeval w229205 r := by
    intro j
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k _).mp (a j).2
    by_cases hs : aeval w229205 s = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hrs, hs]⟩
    · exact ⟨r, s, fun h0 => hs (by rw [h0, map_zero]), by rw [hrs, mul_div_cancel₀ _ hs]⟩
  choose r s hs hrs using w762077
  have hB0 : (∏ j, s j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs j
  have e0 : aeval w229205 (∏ j, s j) * algebraMap K L f =
      ∑ j, aeval w229205 (r j * ∏ i ∈ Finset.univ.erase j, s i) * algebraMap K L (y j) := by
    rw [← ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← Finset.mul_prod_erase _ s (Finset.mem_univ j),
      map_mul, map_mul, ← hrs j]
    ring
  set b := (∏ j, s j).leadingCoeff
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have e1 : aeval w229205 (C b⁻¹ * ∏ j, s j) * algebraMap K L f =
      ∑ j, aeval w229205 (C b⁻¹ * (r j * ∏ i ∈ Finset.univ.erase j, s i)) * algebraMap K L (y j) := by
    simp only [map_mul (aeval w229205) (C b⁻¹), aeval_C, mul_assoc, e0, Finset.mul_sum]
  have h1 : (C b⁻¹ * ∏ j, s j).coeff (∏ j, s j).natDegree = 1 := by
    rw [coeff_C_mul, ← leadingCoeff, inv_mul_cancel₀ hb]
  obtain ⟨π, ρ, w237831, hρ⟩ := w521891 F K k L
  obtain ⟨B, hB⟩ := w199197 π (C b⁻¹ * ∏ j, s j)
  choose c hc using fun j => w199197 π (C b⁻¹ * (r j * ∏ i ∈ Finset.univ.erase j, s i))
  refine ⟨B, c, fun h0 => ?_, ?_⟩
  · have := hB (∏ j, s j).natDegree
    rw [h0, coeff_zero, h1, w237831] at this
    exact zero_ne_one this
  · have e2 := congrArg ρ e1
    rw [w404035 hρ _ B hB x f, map_sum] at e2
    rw [e2]
    exact Finset.sum_congr rfl fun j _ => w404035 hρ _ (c j) (hc j) x (y j)

variable (F) in
theorem w012146.w303945 (h : R.w012146 (algebraMap K L x) fun j => algebraMap K L (y j)) {f : K}
    {c : ι → k[X]} (hc : algebraMap K L f = ∑ j, aeval (algebraMap K L x) (c j) * algebraMap K L (y j)) :
    ∃ c' : ι → F[X], ∀ j, (c' j).map (algebraMap F k) = c j := by
  classical
  have hli : LinearIndependent k fun q : ℕ × ι => algebraMap K L (x ^ q.1 * y q.2) := by
    simpa only [map_mul, map_pow] using h.w988291.w930800
  obtain ⟨N, hN⟩ : ∃ N, ∀ j, (c j).natDegree < N :=
    ⟨Finset.univ.sup (fun j => (c j).natDegree) + 1,
      fun j => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) (Finset.mem_univ j))⟩
  have hsum : algebraMap K L f = ∑ q ∈ Finset.range N ×ˢ Finset.univ,
      (c q.2).coeff q.1 • algebraMap K L (x ^ q.1 * y q.2) := by
    rw [hc, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_eq_sum_range' (hN j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, smul_mul_assoc]
  have hcoeff : ∀ j n, (c j).coeff n ∈ Set.range (algebraMap F k) := by
    intro j n
    by_cases hn : n < N
    · exact w886815 F hli (c := fun q => (c q.2).coeff q.1) (i := (n, j)) hsum
        (Finset.mk_mem_product (Finset.mem_range.mpr hn) (Finset.mem_univ j))
    · rw [coeff_eq_zero_of_natDegree_lt ((hN j).trans_le (not_lt.mp hn))]
      exact ⟨0, map_zero _⟩
  choose c' hc' using fun j => (mem_lifts (c j)).mp ((lifts_iff_coeff_lifts (c j)).mpr (hcoeff j))
  exact ⟨c', hc'⟩

variable (F) in
theorem w012146.w159451 [w523590 k L]
    (h : R.w012146 (algebraMap K L x) fun j => algebraMap K L (y j)) {f : K} (hf : f ≠ 0) :
    ∃ c : F, R.v055553 (algebraMap K L (c • f)) = 1 := by
  classical
  obtain ⟨B, c, hB, e⟩ := h.v028541 F f
  have w592256 : Transcendental k (algebraMap K L x) := w133170 h.w712338.transcendental
  have e' : aeval (algebraMap K L x) (B.map (algebraMap F k)) * algebraMap K L f =
      ∑ j, aeval (algebraMap K L x) ((c j).map (algebraMap F k)) * algebraMap K L (y j) := by
    simpa only [aeval_map_algebraMap, aeval_algebraMap_apply, map_mul, map_sum] using
      congrArg (algebraMap K L) e
  have hB' : B.map (algebraMap F k) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).mpr hB
  have w434634 : aeval (algebraMap K L x) (B.map (algebraMap F k)) ≠ 0 :=
    fun h0 => hB' (transcendental_iff.mp w592256 _ h0)
  have w524057 : algebraMap K L f ≠ 0 := (_root_.map_ne_zero _).mpr hf
  have w728137 := mul_ne_zero w434634 w524057
  have w713276 : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    rw [Finset.univ_eq_empty, Finset.sum_empty] at e'
    exact w728137 e'
  obtain ⟨-, i, hi⟩ := w042951 h.w712338.transcendental (B.map (algebraMap F k))
  obtain ⟨j, i', hj⟩ := h.w958280 fun j => (c j).map (algebraMap F k)
  have hj' : R.v055553 (aeval (algebraMap K L x) (B.map (algebraMap F k)) * algebraMap K L f) =
      R.v055553 (algebraMap k L (((c j).map (algebraMap F k)).coeff i')) := by
    rw [e']
    exact hj
  simp only [coeff_map, ← IsScalarTower.algebraMap_apply] at hi hj'
  have h1 : R.v055553 (algebraMap F L (B.coeff i)) * R.v055553 (algebraMap K L f) =
      R.v055553 (algebraMap F L ((c j).coeff i')) := by
    rw [← hi, ← map_mul, hj']
  have hd : R.v055553 (algebraMap F L ((c j).coeff i')) ≠ 0 := by
    rw [← hj']
    exact (Valuation.ne_zero_iff _).mpr w728137
  refine ⟨B.coeff i / (c j).coeff i', ?_⟩
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, map_div₀, map_mul, map_div₀,
    div_mul_eq_mul_div, h1, div_self hd]

variable (F) in
theorem w920838.w159451 [w523590 k L] [w523590 w091031 w084172] (h : R.w920838 K) {f : K} (hf : f ≠ 0) :
    ∃ c : F, R.v055553 (algebraMap K L (c • f)) = 1 := by
  obtain ⟨x, n, y, hy⟩ := h.w631965
  exact hy.w159451 F hf

theorem w595652.w159451 [w523590 k L] [w523590 w091031 w084172] {t : L} (h : R.w595652 t) {f : L}
    (hf : f ≠ 0) : ∃ c : k, R.v055553 (c • f) = 1 := by
  obtain ⟨n, y, hy⟩ := h.w631965
  have hy' : R.w012146 (algebraMap L L t) fun j => algebraMap L L (y j) := hy
  obtain ⟨c, hc⟩ := hy'.w159451 k (K := L) hf
  exact ⟨c, hc⟩

end v760493

end w439130.w250134
