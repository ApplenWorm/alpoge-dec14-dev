import P.M67850

noncomputable section

namespace w439130.w469703

open Classical

namespace w236493

def w682062 (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) : Subring (PadicAlgCl p) :=
  Subring.closure (insert ζ (algebraMap ℚ_[p] (PadicAlgCl p) '' {b | ‖b‖ ≤ 1}))

def w767388 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) : Prop :=
  (∀ a ∈ F, ∀ b ∈ F, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a ∈ F, ∀ b ∈ F,
    ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
  ∀ b : ℚ_[p], ‖b‖ = 1 → ‖l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ ‖(p : PadicAlgCl p)‖

def Frame (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (e m : ℕ)
    (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p)) : Prop :=
  0 < e ∧ 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧ ζ ∈ F ∧ π ∈ F ∧
  (∀ k, u.coeff k ∈ w682062 p ζ) ∧ u.natDegree < e ∧
  π ^ e = (p : PadicAlgCl p) * u.eval π ∧ ‖u.eval π‖ = 1 ∧
  (∀ x ∈ F, ‖x‖ ≤ 1 →
    ∃ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ w682062 p ζ) ∧ x = U.eval π) ∧
  (∀ G : Polynomial (PadicAlgCl p), (∀ k, G.coeff k ∈ w682062 p ζ) → G.eval π = 0 →
    ∃ S : Polynomial (PadicAlgCl p), (∀ k, S.coeff k ∈ w682062 p ζ) ∧
      G = (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u) * S) ∧
  ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n

theorem w240945 (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    ∃ y : PadicAlgCl p, IsAlgebraic ℚ y ∧ x ∈ IntermediateField.adjoin ℚ_[p] {y} := by
  have : IsKrasner ℚ_[p] (PadicAlgCl p) := IsKrasner.of_completeSpace ℚ_[p] (PadicAlgCl p)
  have hxi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have w054190 : (minpoly ℚ_[p] x).Monic := minpoly.monic hxi
  have w651468 : (minpoly ℚ_[p] x).aeval x = 0 := minpoly.aeval ℚ_[p] x
  have w381865 : (minpoly ℚ_[p] x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  let S : Finset (PadicAlgCl p) :=
    {z ∈ ((minpoly ℚ_[p] x).rootSet (PadicAlgCl p)).toFinset | z ≠ x}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun z => ‖x - z‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ x' : PadicAlgCl p, IsConjRoot ℚ_[p] x x' → x ≠ x' → δ ≤ ‖x - x'‖ := by
    intro x' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun z => ‖x - z‖) (‖x - x'‖)
      apply Finset.mem_image_of_mem
      simp only [Finset.mem_filter, Set.mem_toFinset, S]
      rw [← isConjRoot_iff_mem_minpoly_rootSet hxi]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet hxi] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  have hε : (δ / (max ‖x‖ 1)) ^ (minpoly ℚ_[p] x).natDegree
      / ((minpoly ℚ_[p] x).natDegree + 1) > 0 := by positivity
  obtain ⟨g, gmon, w789529, w221303⟩ :=
    Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
      (Padic.denseRange_ratCast p) w054190 hε
  obtain ⟨b, hb, hab⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      (L := PadicAlgCl p) hε w651468 w054190 (gmon.map _)
      (by rw [Polynomial.natDegree_map]; exact w789529.symm) w221303 (IsAlgClosed.splits _)
  have hab : ‖x - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖x‖ 1) > 0).ne'] using hab
    · simp [w381865]
    · positivity
  refine ⟨b, ⟨g, gmon.ne_zero, ?_⟩, ?_⟩
  · have h := (Polynomial.mem_aroots'.mp hb).2
    rwa [Polynomial.aeval_map_algebraMap] at h
  · exact IsKrasner.krasner (minpoly.irreducible hxi).separable (IsAlgClosed.splits _)
      (Algebra.IsIntegral.isIntegral b) fun x' h1 h2 => lt_of_lt_of_le hab (norm_sub_le x' h1 h2)

theorem w163029 (p : ℕ) [Fact p.Prime] :
    ∃ Fs : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p), Monotone Fs ∧
      (∀ n, FiniteDimensional ℚ_[p] (Fs n)) ∧ ∀ x, ∃ n, x ∈ Fs n := by
  obtain ⟨e, he⟩ := (Algebraic.countable ℚ (PadicAlgCl p)).exists_eq_range
    ⟨0, isAlgebraic_zero⟩
  refine ⟨fun n => IntermediateField.adjoin ℚ_[p] (e '' Set.Iic n), ?_, ?_, ?_⟩
  · intro m n hmn
    exact IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  · intro n
    have : Finite (e '' Set.Iic n) := ((Set.finite_Iic n).image e).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  · intro x
    obtain ⟨y, hy, hxy⟩ := w240945 p x
    have hy' : y ∈ Set.range e := he ▸ hy
    obtain ⟨n, rfl⟩ := hy'
    refine ⟨n, IntermediateField.adjoin.mono _ _ _ ?_ hxy⟩
    exact Set.singleton_subset_iff.mpr ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩

theorem w342525 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] F = (p : ℝ) ^ (-k) := by
  set y : F := ⟨x, hx⟩
  have hyi : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  have hdvd := minpoly.degree_dvd hyi
  rw [IntermediateField.minpoly_eq] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hxi : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hd : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hxi
  have h1 : ‖x‖ = ‖(minpoly ℚ_[p] x).coeff 0‖ ^ (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) := by
    rw [← PadicAlgCl.spectralNorm_eq]
    exact spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] (PadicAlgCl p) x
  have h2 : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have : (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) * ((minpoly ℚ_[p] x).natDegree : ℝ) = 1 := by
      field_simp
    rw [this, Real.rpow_one]
  have hc0 : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hxi hx0
  refine ⟨((minpoly ℚ_[p] x).coeff 0).valuation * c, ?_⟩
  rw [hc, pow_mul, h2, Padic.norm_eq_zpow_neg_valuation hc0, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem w978495 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (D : ℕ) (x y : PadicAlgCl p) (hx : x ∈ F) (hy : y ∈ F) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (a b q : ℤ) (ha : ‖x‖ ^ D = (p : ℝ) ^ (-a)) (hb : ‖y‖ ^ D = (p : ℝ) ^ (-b)) :
    x * y ^ q ∈ F ∧ x * y ^ q ≠ 0 ∧ ‖x * y ^ q‖ ^ D = (p : ℝ) ^ (-(a + b * q)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨F.mul_mem hx (zpow_mem hy q), mul_ne_zero hx0 (zpow_ne_zero q hy0), ?_⟩
  rw [norm_mul, norm_zpow, mul_pow, ha, ← zpow_natCast, ← zpow_mul, mul_comm _ (D : ℤ),
    zpow_mul, zpow_natCast, hb, ← zpow_mul, ← zpow_add₀ hp0]
  congr 1
  ring

theorem w529599 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ π ∈ F, ∃ e : ℕ, 0 < e ∧ ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  set D := Module.finrank ℚ_[p] F with w134855
  have hD : 0 < D := Module.finrank_pos
  have w675870 : (p : PadicAlgCl p) ∈ F := IntermediateField.natCast_mem F p
  have hpne : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p
  have w105227 : ‖(p : PadicAlgCl p)‖ ^ D = (p : ℝ) ^ (-(D : ℤ)) := by
    rw [hpn, inv_pow, zpow_neg, zpow_natCast]
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ F, x ≠ 0 ∧ ‖x‖ ^ D = (p : ℝ) ^ (-(n : ℤ)) :=
    ⟨D, hD, _, w675870, hpne, w105227⟩
  set g := Nat.find hex with w799495
  obtain ⟨hg0, π, w260178, w452736, w606562⟩ := Nat.find_spec hex
  have w157548 : ∀ x ∈ F, x ≠ 0 → ∀ k : ℤ, ‖x‖ ^ D = (p : ℝ) ^ (-k) → ∃ n : ℤ, k = g * n := by
    intro x hx hx0 k hk
    obtain ⟨hm, hm0, w413249⟩ := w978495 p F D x π hx w260178 hx0 w452736 k g (-(k / g)) hk w606562
    have hg : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hr : k + g * -(k / g) = k % g := by rw [Int.emod_def]; ring
    rw [hr] at w413249
    have hr0 : 0 ≤ k % g := Int.emod_nonneg k hg
    have w840286 : k % g < g := Int.emod_lt_of_pos k (by exact_mod_cast hg0)
    by_cases hz : k % g = 0
    · have w105152 := Int.mul_ediv_add_emod k g
      exact ⟨k / g, by linarith⟩
    · exfalso
      have hpos : 0 < (k % g).toNat := by omega
      have hlt : (k % g).toNat < g := by omega
      refine Nat.find_min hex hlt ⟨hpos, _, hm, hm0, ?_⟩
      rw [Int.toNat_of_nonneg hr0]
      exact w413249
  obtain ⟨e, he⟩ := w157548 _ w675870 hpne D w105227
  have he0 : 0 < e := by
    have : (0 : ℤ) < g * e := by rw [← he]; exact_mod_cast hD
    exact pos_of_mul_pos_right this (by exact_mod_cast hg0.le)
  have w428071 : 0 < ‖π‖ := norm_pos_iff.mpr w452736
  refine ⟨π, w260178, e.toNat, by omega, ?_, ?_⟩
  · refine (pow_left_inj₀ (by positivity) (norm_nonneg _) hD.ne').mp ?_
    rw [w105227, ← pow_mul, mul_comm, pow_mul, w606562, ← zpow_natCast, ← zpow_mul,
      Int.toNat_of_nonneg he0.le, he]
    congr 1
    ring
  · intro x hx hx0
    obtain ⟨k, hk⟩ := w342525 p F x hx hx0
    obtain ⟨n, hn⟩ := w157548 x hx hx0 k hk
    refine ⟨n, (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) n) hD.ne').mp ?_⟩
    rw [hk, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul,
      zpow_natCast, w606562, ← zpow_mul, hn]
    congr 1
    ring

theorem w131773 {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ = ‖x‖ :=
  PadicAlgCl.norm_extends p x

theorem w521279 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), w131773, Padic.norm_p]

theorem w185359 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [w521279]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem w425515 (p : ℕ) [Fact p.Prime] : 0 < ‖(p : PadicAlgCl p)‖ := by
  rw [w521279]
  exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem w827323 {p : ℕ} [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) :
    ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), w131773]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr h)

theorem w356473 {p : ℕ} [Fact p.Prime] (n : ℕ) (h : p ∣ n) :
    ‖(n : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)

theorem w575968 {p : ℕ} [Fact p.Prime] (η : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hη : η ^ m = 1) : ‖η‖ = 1 := by
  have h : ‖η‖ ^ m = 1 := by rw [← norm_pow, hη, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h

theorem w591846 {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

theorem w140467 {p : ℕ} [Fact p.Prime] (η : PadicAlgCl p) (m : ℕ) (w527694 : ¬ p ∣ m)
    (hη : η ^ m = 1) (w713276 : η ≠ 1) : ‖η - 1‖ = 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact w527694 (dvd_zero p))
  have h1 : ‖η‖ = 1 := w575968 η m hm hη
  have hle : ‖η - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [h1, norm_neg, norm_one, max_self]
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hs : (∑ i ∈ Finset.range m, η ^ i) = 0 := by
    have h := geom_sum_mul η m
    rw [hη, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr w713276)
  have w835561 : (m : PadicAlgCl p) = ∑ i ∈ Finset.range m, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, hs, sub_zero]
    simp
  have hlt' : ‖(m : PadicAlgCl p)‖ < 1 := by
    rw [w835561]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (η - 1))
      fun i _ => ?_).trans_lt hlt
    rw [norm_sub_rev]
    exact w591846 η h1.le i
  rw [w827323 m w527694] at hlt'
  exact lt_irrefl _ hlt'

theorem w693748 {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) (hb : ‖b‖ ≤ 1) (t : ℝ)
    (ht : ‖a - b‖ ≤ t) (w038255 : t ≤ 1) :
    ‖a ^ p - b ^ p‖ ≤ max (‖(p : PadicAlgCl p)‖ * t) (t ^ p) := by
  have hp := (Fact.out : p.Prime)
  have w846707 : 0 ≤ t := (norm_nonneg _).trans ht
  have key : a ^ p - b ^ p = ∑ i ∈ Finset.range p,
      (a - b) ^ (i + 1) * b ^ (p - (i + 1)) * (p.choose (i + 1) : PadicAlgCl p) := by
    have h := add_pow (a - b) b p
    rw [sub_add_cancel] at h
    rw [h, Finset.sum_range_succ']
    simp
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (le_max_of_le_right (pow_nonneg w846707 p)) fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have w539633 : ‖b‖ ^ (p - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  rcases Nat.lt_or_ge (i + 1) p with hlt | w112245
  · refine le_max_of_le_left ?_
    have h1 : ‖a - b‖ ^ (i + 1) ≤ t :=
      (pow_le_of_le_one (norm_nonneg _) (ht.trans w038255) (Nat.succ_ne_zero i)).trans ht
    have h2 : ‖((p.choose (i + 1) : ℕ) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ :=
      w356473 _ (hp.dvd_choose_self (Nat.succ_ne_zero i) hlt)
    calc ‖a - b‖ ^ (i + 1) * ‖b‖ ^ (p - (i + 1)) * ‖((p.choose (i + 1) : ℕ) : PadicAlgCl p)‖
        ≤ t * 1 * ‖(p : PadicAlgCl p)‖ := by
          gcongr
      _ = ‖(p : PadicAlgCl p)‖ * t := by ring
  · have hip : i + 1 = p := by omega
    refine le_max_of_le_right ?_
    rw [hip, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) ht p

theorem w602131 {p : ℕ} [Fact p.Prime] (τ : ℝ) (hτ : τ ≤ 1) (a b : PadicAlgCl p)
    (hb : ‖b‖ ≤ 1) (t : ℝ) (w846707 : 0 ≤ t) (w742455 : t ≤ τ) (hab : ‖a - b‖ ≤ t)
    (n : ℕ) :
    ‖a ^ (p ^ n) - b ^ (p ^ n)‖ ≤ (max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1))) ^ n * t := by
  have hp := (Fact.out : p.Prime)
  have w551961 : 0 ≤ τ := w846707.trans w742455
  have w308160 : 0 ≤ max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) := le_max_of_le_left (norm_nonneg _)
  have w239942 : max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) ≤ 1 :=
    max_le (w185359 p).le (pow_le_one₀ w551961 hτ)
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    set l := max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1))
    have hs0 : 0 ≤ l ^ n * t := mul_nonneg (pow_nonneg w308160 n) w846707
    have w479874 : l ^ n * t ≤ τ := (mul_le_of_le_one_left w846707 (pow_le_one₀ w308160 w239942)).trans w742455
    have h := w693748 (a ^ (p ^ n)) (b ^ (p ^ n))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) (l ^ n * t) ih (w479874.trans hτ)
    rw [pow_succ, pow_mul, pow_mul]
    refine h.trans (max_le ?_ ?_)
    · rw [pow_succ]
      have : ‖(p : PadicAlgCl p)‖ ≤ l := le_max_left _ _
      nlinarith
    · set s := l ^ n * t
      have hps : s ^ p = s ^ (p - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      have h1 : s ^ (p - 1) ≤ τ ^ (p - 1) := pow_le_pow_left₀ hs0 w479874 _
      have h2 : τ ^ (p - 1) ≤ l := le_max_right _ _
      rw [hps, pow_succ]
      calc s ^ (p - 1) * s ≤ l * s := by gcongr; exact h1.trans h2
        _ = l ^ n * l * t := by ring

theorem w009422 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (N : ℕ) (hN : 0 < N) (x : PadicAlgCl p) (hx : x ∈ F)
    (hx1 : ‖x‖ ≤ 1) (hq : ‖x ^ (p ^ N) - x‖ < 1) :
    ∃ ω ∈ F, ω ^ (p ^ N) = ω ∧ ‖ω - x‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ‖x ^ (p ^ N) - x‖ := ⟨_, rfl⟩
  rw [← hτ] at hq
  have w551961 : 0 ≤ τ := hτ ▸ norm_nonneg _
  obtain ⟨l, hl⟩ : ∃ l, l = max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) := ⟨_, rfl⟩
  have w308160 : 0 ≤ l := hl ▸ le_max_of_le_left (norm_nonneg _)
  have w239942 : l < 1 := hl ▸ max_lt (w185359 p)
    (pow_lt_one₀ w551961 hq (by have := hp.two_le; omega))
  let s : ℕ → PadicAlgCl p := fun n => x ^ ((p ^ N) ^ n)
  have hs1 : ∀ n, ‖s n‖ ≤ 1 := fun n => by
    simp only [s, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
  have hsucc : ∀ n, s (n + 1) = s n ^ (p ^ N) := fun n => by
    simp only [s, pow_succ, pow_mul]
  have w424931 : ∀ n, ‖s (n + 1) - s n‖ ≤ τ * l ^ n := by
    intro n
    induction n with
    | zero => simp [s, hτ]
    | succ n ih =>
      have e : s (n + 1 + 1) - s (n + 1) = s (n + 1) ^ (p ^ N) - s n ^ (p ^ N) := by
        rw [hsucc (n + 1), ← hsucc n]
      rw [e]
      have ht : τ * l ^ n ≤ τ := mul_le_of_le_one_right w551961 (pow_le_one₀ w308160 w239942.le)
      have h := w602131 τ hq.le (s (n + 1)) (s n) (hs1 _) (τ * l ^ n)
        (mul_nonneg w551961 (pow_nonneg w308160 n)) ht ih N
      rw [← hl] at h
      refine h.trans ?_
      have : l ^ N ≤ l := pow_le_of_le_one w308160 w239942.le hN.ne'
      calc l ^ N * (τ * l ^ n) ≤ l * (τ * l ^ n) := by gcongr
        _ = τ * l ^ (n + 1) := by ring
  have w892588 : CauchySeq s := by
    refine cauchySeq_of_le_geometric l τ w239942 fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact w424931 n
  have hcomp : IsComplete ((F.toSubalgebra.toSubmodule : Set (PadicAlgCl p))) := by
    have : CompleteSpace F.toSubalgebra.toSubmodule := FiniteDimensional.complete ℚ_[p] _
    exact completeSpace_coe_iff_isComplete.mp this
  obtain ⟨ω, w038046, hlim⟩ := cauchySeq_tendsto_of_isComplete hcomp
    (fun n => by show x ^ ((p ^ N) ^ n) ∈ F; exact pow_mem hx _) w892588
  refine ⟨ω, w038046, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds ω) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds (ω ^ (p ^ N))) := by
      simp_rw [hsucc]
      exact hlim.pow _
    exact tendsto_nhds_unique h2 h1
  · have w700477 : ∀ n, ‖s n - x‖ ≤ τ := by
      intro n
      induction n with
      | zero => simp [s, w551961]
      | succ n ih =>
        rw [← sub_add_sub_cancel (s (n + 1)) (s n) x]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        exact (w424931 n).trans (mul_le_of_le_one_right w551961 (pow_le_one₀ w308160 w239942.le))
    have ht : Filter.Tendsto (fun n => ‖s n - x‖) Filter.atTop (nhds ‖ω - x‖) :=
      (hlim.sub_const x).norm
    exact (le_of_tendsto' ht w700477).trans_lt hq

def w410554 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ F ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨F.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hb.2⟩
  one_mem' := ⟨F.one_mem, norm_one.le⟩
  add_mem' {a b} ha hb := ⟨F.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨F.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨F.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def w265934 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Ideal (w410554 p F) where
  carrier := {x | ‖(x : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖((a : PadicAlgCl p) + b)‖ < 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : PadicAlgCl p))‖ < 1
    simp
  smul_mem' c {x} hx := by
    show ‖((c : PadicAlgCl p) * x)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans_lt hx

theorem w967056 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (x : w410554 p F) : x ∈ w265934 p F ↔ ‖(x : PadicAlgCl p)‖ < 1 := Iff.rfl

theorem w182756 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    (w265934 p F).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · rw [w967056] at h
    simp at h
  · rw [w967056, not_lt] at hx
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 := le_antisymm x.2.2 hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    let y : w410554 p F := ⟨(x : PadicAlgCl p)⁻¹, F.inv_mem x.2.1, by
      rw [norm_inv, hx1, inv_one]⟩
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← hyx]
    exact J.mul_mem_left y hxJ

theorem w245606 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : Finite (w410554 p F ⧸ w265934 p F) := by
  have : ProperSpace F.toSubalgebra.toSubmodule := FiniteDimensional.proper ℚ_[p] _
  have hK : IsCompact ((Subtype.val : F.toSubalgebra.toSubmodule → PadicAlgCl p) ''
      Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image continuous_subtype_val
  obtain ⟨t, w082701, htf, hcov⟩ := hK.finite_cover_balls zero_lt_one
  have := htf.to_subtype
  have hmem : ∀ z ∈ t, z ∈ w410554 p F := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := w082701 hz
    refine ⟨w.2, ?_⟩
    simpa using hw
  refine Finite.of_surjective
    (fun z : t => Ideal.Quotient.mk (w265934 p F) ⟨z.1, hmem z.1 z.2⟩) ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxK : (x : PadicAlgCl p) ∈ (Subtype.val : F.toSubalgebra.toSubmodule → PadicAlgCl p) ''
      Metric.closedBall 0 1 :=
    ⟨⟨x.1, x.2.1⟩, by simpa using x.2.2, rfl⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hcov hxK)
  refine ⟨⟨z, hz⟩, ?_⟩
  apply Ideal.Quotient.eq.mpr
  rw [w967056]
  show ‖z - (x : PadicAlgCl p)‖ < 1
  rw [← dist_eq_norm, dist_comm]
  exact Metric.mem_ball.mp hxz

theorem w249111 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ζ ∈ F, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧
      ∀ x ∈ F, ‖x‖ ≤ 1 → ‖x‖ < 1 ∨ ∃ j : ℕ, ‖x - ζ ^ j‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have := w182756 p F
  let _ : Field (w410554 p F ⧸ w265934 p F) := Ideal.Quotient.field _
  have := w245606 p F
  let _ := Fintype.ofFinite (w410554 p F ⧸ w265934 p F)
  have hpk : ((p : w410554 p F ⧸ w265934 p F)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (w265934 p F))]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [w967056]
    push_cast
    exact w185359 p
  have : CharP (w410554 p F ⧸ w265934 p F) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr hpk
  obtain ⟨n, -, hcard⟩ := FiniteField.card (w410554 p F ⧸ w265934 p F) p
  have hn : 0 < (n : ℕ) := n.pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (w410554 p F ⧸ w265934 p F)ˣ)
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective (g : w410554 p F ⧸ w265934 p F)
  have hq : ‖(x0 : PadicAlgCl p) ^ (p ^ (n : ℕ)) - x0‖ < 1 := by
    have h : Ideal.Quotient.mk (w265934 p F) (x0 ^ (p ^ (n : ℕ))) =
        Ideal.Quotient.mk (w265934 p F) x0 := by
      rw [map_pow, hx0, ← hcard, FiniteField.pow_card]
    have h2 := Ideal.Quotient.eq.mp h
    rw [w967056] at h2
    push_cast at h2
    exact h2
  obtain ⟨ζ, w110550, w665688, w141934⟩ := w009422 p F n hn x0 x0.2.1 x0.2.2 hq
  have w840715 : ‖(x0 : PadicAlgCl p)‖ = 1 := by
    refine le_antisymm x0.2.2 (not_lt.mp fun h => ?_)
    have : Ideal.Quotient.mk (w265934 p F) x0 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((w967056 x0).mpr h)
    rw [hx0] at this
    exact g.ne_zero this
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rw [← sub_add_cancel ζ x0]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le w141934.le x0.2.2)
  have w396909 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, w840715] at w141934
    exact lt_irrefl _ w141934
  have w094685 : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.pos
  have w423175 : 1 < p ^ (n : ℕ) := Nat.one_lt_pow hn.ne' hp.one_lt
  refine ⟨ζ, w110550, p ^ (n : ℕ) - 1, by omega, ?_, ?_, ?_⟩
  · intro h
    have h2 : p ∣ p ^ (n : ℕ) := dvd_pow_self p hn.ne'
    have h3 := Nat.dvd_sub h2 h
    rw [Nat.sub_sub_self w094685] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · have h : ζ ^ (p ^ (n : ℕ) - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel w094685, w665688, one_mul]
    exact mul_right_cancel₀ w396909 h
  · intro x hx hx1
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact Or.inl h
    right
    let w296434 : w410554 p F := ⟨x, hx, hx1⟩
    let w907214 : w410554 p F := ⟨ζ, w110550, hζ1⟩
    have hxo : Ideal.Quotient.mk (w265934 p F) w296434 ≠ 0 := by
      intro h0
      have := (w967056 w296434).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact absurd h (not_le.mpr this)
    have w301403 : Ideal.Quotient.mk (w265934 p F) w907214 = g := by
      rw [← hx0]
      refine Ideal.Quotient.eq.mpr ((w967056 _).mpr ?_)
      exact w141934
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hxo))
    have hj' : g ^ j = Units.mk0 _ hxo := hj
    refine ⟨j, ?_⟩
    have hjk : Ideal.Quotient.mk (w265934 p F) w296434 =
        Ideal.Quotient.mk (w265934 p F) (w907214 ^ j) := by
      rw [map_pow, w301403, ← Units.val_pow_eq_pow_val, hj', Units.val_mk0]
    have h2 := (w967056 _).mp (Ideal.Quotient.eq.mp hjk)
    push_cast at h2
    exact h2

def w110025 (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

theorem w435686 {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) : ‖w110025 p b‖ = ‖b‖ := by
  rw [PadicInt.norm_def]
  exact w131773 _

theorem w785388 {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) :
    ∀ r ∈ w682062 p ζ, ∃ B : Polynomial ℤ_[p], r = B.eval₂ (w110025 p) ζ := by
  intro r hr
  have : w682062 p ζ ≤ (Polynomial.eval₂RingHom (w110025 p) ζ).range := by
    refine Subring.closure_le.mpr ?_
    rintro y (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · let b' : ℤ_[p] := ⟨b, hb⟩
      exact ⟨Polynomial.C b', by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl⟩
  obtain ⟨B, hB⟩ := this hr
  exact ⟨B, hB.symm⟩

theorem w354976 {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hζ : ζ ^ m = 1) (n : ℕ) : ‖(minpoly ℚ_[p] ζ).coeff n‖ ≤ 1 := by
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have h : spectralValue (minpoly ℚ_[p] ζ) ≤ 1 := by
    have : spectralNorm ℚ_[p] (PadicAlgCl p) ζ = 1 := by
      rw [PadicAlgCl.spectralNorm_eq]; exact w575968 ζ m hm hζ
    exact this.le
  exact (spectralValue_le_one_iff (minpoly.monic hint)).mp h n

theorem w443155 {p : ℕ} [Fact p.Prime] {d : ℕ} (A : Matrix (Fin d) (Fin d) (PadicAlgCl p))
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have w728137 : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hA _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact w728137
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact w728137

theorem w916977 {p : ℕ} [Fact p.Prime] {d : ℕ} (z : Fin d → PadicAlgCl p)
    (hz : ∀ i, ‖z i‖ ≤ 1) (w808970 : ∀ i j, i ≠ j → ‖z i - z j‖ = 1) (c : Fin d → PadicAlgCl p)
    (ε : ℝ) (hε : 0 ≤ ε) (w573381 : ∀ i, ‖∑ j, c j * z i ^ (j : ℕ)‖ ≤ ε) (j : Fin d) :
    ‖c j‖ ≤ ε := by
  have w557112 : ‖(Matrix.vandermonde z).det‖ = 1 := by
    rw [Matrix.det_vandermonde, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_eq_one fun k hk => w808970 k i ?_
    rintro rfl
    simp at hk
  have w090100 : (Matrix.vandermonde z).det ≠ 0 := by
    intro h; rw [h, norm_zero] at w557112; exact zero_ne_one w557112
  have hv' : (Matrix.vandermonde z).mulVec c = fun i => ∑ j, c j * z i ^ (j : ℕ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hadj : (Matrix.vandermonde z).adjugate.mulVec ((Matrix.vandermonde z).mulVec c) =
      (Matrix.vandermonde z).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have key : c j = ((Matrix.vandermonde z).det)⁻¹ *
      ((Matrix.vandermonde z).adjugate.mulVec ((Matrix.vandermonde z).mulVec c)) j := by
    rw [hadj, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ w090100, one_mul]
  rw [key, norm_mul, norm_inv, w557112, inv_one, one_mul, hv']
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun i _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (w573381 i)
  rw [Matrix.adjugate_apply]
  refine w443155 _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · rw [Matrix.vandermonde_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz _)

theorem w488948 {p : ℕ} [Fact p.Prime] (ζ z : PadicAlgCl p)
    (hz : minpoly ℚ_[p] z = minpoly ℚ_[p] ζ) (P : Polynomial ℚ_[p]) :
    ‖Polynomial.aeval z P‖ = ‖Polynomial.aeval ζ P‖ := by
  obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp
    ((Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).mp hz)
  rw [← hσ, AlgEquiv.smul_def, Polynomial.aeval_algHom_apply, ← PadicAlgCl.spectralNorm_eq,
    ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv]

theorem w939897 {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (w527694 : ¬ p ∣ m)
    (hζ : ζ ^ m = 1) (B : Polynomial ℤ_[p]) (hB : ‖B.eval₂ (w110025 p) ζ‖ < 1) :
    ∃ C : Polynomial ℤ_[p],
      B.eval₂ (w110025 p) ζ = (p : PadicAlgCl p) * C.eval₂ (w110025 p) ζ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact w527694 (dvd_zero p))
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hgm : (minpoly ℚ_[p] ζ).Monic := minpoly.monic hint
  have hlift : minpoly ℚ_[p] ζ ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨(minpoly ℚ_[p] ζ).coeff n, w354976 ζ m hm hζ n⟩, rfl⟩
  obtain ⟨w180953, w455624, w795580, w295639⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
  have w372449 : 0 < (minpoly ℚ_[p] ζ).natDegree := minpoly.natDegree_pos hint
  have hg1 : w180953 ≠ 1 := by
    intro h
    rw [← w795580, h, Polynomial.natDegree_one] at w372449
    exact lt_irrefl _ w372449
  have w000881 : ∀ (Q : Polynomial ℤ_[p]) (y : PadicAlgCl p),
      Q.eval₂ (w110025 p) y = Polynomial.aeval y (Q.map PadicInt.Coe.ringHom) := by
    intro Q y
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have w816233 : w180953.eval₂ (w110025 p) ζ = 0 := by
    rw [w000881, w455624]; exact minpoly.aeval _ _
  have w885552 : B.eval₂ (w110025 p) ζ = (B %ₘ w180953).eval₂ (w110025 p) ζ := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div B w180953]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, w816233, zero_mul, add_zero]
  set R := B %ₘ w180953
  set d := (minpoly ℚ_[p] ζ).natDegree
  have w914978 : R.natDegree < d := w795580 ▸ Polynomial.natDegree_modByMonic_lt B w295639 hg1
  set w763547 := (minpoly ℚ_[p] ζ).map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hsep : w763547.Separable := ((minpoly.irreducible hint).separable).map
  have hnd : w763547.roots.Nodup := Polynomial.nodup_roots hsep
  have w735844 : w763547.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits w763547)]
    exact Polynomial.natDegree_map _
  classical
  have hcs : w763547.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnd, w735844]
  let e := Finset.equivFinOfCardEq hcs
  let z : Fin d → PadicAlgCl p := fun i => (e.symm i).1
  have w339743 : ∀ i, Polynomial.aeval (z i) (minpoly ℚ_[p] ζ) = 0 := by
    intro i
    have h := (e.symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hgm),
      Polynomial.IsRoot, Polynomial.eval_map] at h
    rw [Polynomial.aeval_def]
    exact h
  have w679709 : ∀ i, minpoly ℚ_[p] (z i) = minpoly ℚ_[p] ζ := fun i =>
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) (w339743 i) hgm).symm
  have w172296 : ∀ i, z i ^ m = 1 := by
    intro i
    have hdvd : minpoly ℚ_[p] ζ ∣ Polynomial.X ^ m - 1 :=
      minpoly.dvd ℚ_[p] ζ (by simp [hζ])
    obtain ⟨h, hh⟩ := hdvd
    have := congrArg (Polynomial.aeval (z i)) hh
    rw [map_mul, w339743 i, zero_mul] at this
    simpa [sub_eq_zero] using this
  have w922698 : ∀ i, ‖z i‖ ≤ 1 := fun i => (w575968 (z i) m hm (w172296 i)).le
  have w808970 : ∀ i j, i ≠ j → ‖z i - z j‖ = 1 := by
    intro i j hij
    have w004750 : z j ≠ 0 := by
      intro h0; have := w172296 j; rw [h0, zero_pow hm.ne'] at this; exact zero_ne_one this
    have w713276 : z i / z j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq w004750] at h
      exact hij (e.symm.injective (Subtype.ext h))
    have w462571 : (z i / z j) ^ m = 1 := by rw [div_pow, w172296 i, w172296 j, div_one]
    have h1 := w140467 (z i / z j) m w527694 w462571 w713276
    have h2 : z i - z j = z j * (z i / z j - 1) := by field_simp
    rw [h2, norm_mul, h1, w575968 (z j) m hm (w172296 j), mul_one]
  have w184270 : ∀ i, ‖R.eval₂ (w110025 p) (z i)‖ = ‖B.eval₂ (w110025 p) ζ‖ := by
    intro i
    rw [w885552, w000881, w000881]
    exact w488948 ζ (z i) (w679709 i) _
  have w639332 : ∀ j : Fin d, ‖w110025 p (R.coeff j)‖ ≤ ‖B.eval₂ (w110025 p) ζ‖ := by
    refine w916977 z w922698 w808970 (fun j => w110025 p (R.coeff j)) _ (norm_nonneg _) ?_
    intro i
    rw [← w184270 i, Polynomial.eval₂_eq_sum_range' _ w914978,
      ← Fin.sum_univ_eq_sum_range (fun k => w110025 p (R.coeff k) * z i ^ k) d]
  have hdvd : Polynomial.C (p : ℤ_[p]) ∣ R := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro k
    rcases lt_or_ge k d with hk | hk
    · have h := (w639332 ⟨k, hk⟩).trans_lt hB
      rw [w435686] at h
      exact (PadicInt.norm_lt_one_iff_dvd _).mp h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (w914978.trans_le hk)]
      exact dvd_zero _
  obtain ⟨C, hC⟩ := hdvd
  refine ⟨C, ?_⟩
  rw [w885552, hC, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_natCast]

theorem w349099 {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (w527694 : ¬ p ∣ m)
    (hζ : ζ ^ m = 1) :
    ∀ r ∈ w682062 p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact w527694 (dvd_zero p))
  have hle : ∀ B : Polynomial ℤ_[p], ‖B.eval₂ (w110025 p) ζ‖ ≤ 1 := by
    intro B
    rw [Polynomial.eval₂_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow, w575968 ζ m hm hζ, one_pow, mul_one, w435686]
    exact PadicInt.norm_le_one _
  have hp0 := w425515 p
  have key : ∀ N : ℕ, ∀ B : Polynomial ℤ_[p],
      ‖(p : PadicAlgCl p)‖ ^ N < ‖B.eval₂ (w110025 p) ζ‖ →
        ∃ k : ℕ, ‖B.eval₂ (w110025 p) ζ‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
    intro N
    induction N with
    | zero =>
      intro B h
      rw [pow_zero] at h
      exact absurd (hle B) (not_le.mpr h)
    | succ N ih =>
      intro B h
      rcases (hle B).lt_or_eq with hlt | heq
      · obtain ⟨C, hC⟩ := w939897 ζ m w527694 hζ B hlt
        have hC' : ‖(p : PadicAlgCl p)‖ ^ N < ‖C.eval₂ (w110025 p) ζ‖ := by
          rw [hC, norm_mul, pow_succ, mul_comm] at h
          exact lt_of_mul_lt_mul_left h hp0.le
        obtain ⟨k, hk⟩ := ih C hC'
        exact ⟨k + 1, by rw [hC, norm_mul, hk, pow_succ, mul_comm]⟩
      · exact ⟨0, by rw [heq, pow_zero]⟩
  intro r hr hr0
  obtain ⟨B, rfl⟩ := w785388 ζ r hr
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hr0) (w185359 p)
  exact key N B hN

theorem w415507 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ζ ∈ F, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧
      (∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ w682062 p ζ, ‖x - r‖ < 1) ∧
      ∀ r ∈ w682062 p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
  obtain ⟨ζ, w110550, m, hm, w527694, w124710, hres⟩ := w249111 p F
  refine ⟨ζ, w110550, m, hm, w527694, w124710, fun x hx hx1 => ?_, w349099 ζ m w527694 w124710⟩
  rcases hres x hx hx1 with h | ⟨j, hj⟩
  · exact ⟨0, (w682062 p ζ).zero_mem, by rwa [sub_zero]⟩
  · exact ⟨ζ ^ j, (w682062 p ζ).pow_mem (Subring.subset_closure (Set.mem_insert _ _)) j, hj⟩

theorem w915740 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem w028726 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) : ∀ r ∈ w682062 p ζ, r ∈ F := by
  intro r hr
  have h : w682062 p ζ ≤ F.toSubalgebra.toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | ⟨b, -, rfl⟩)
    · exact hζ
    · exact F.algebraMap_mem b
  exact h hr

theorem w603583 (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (w124710 : ζ ^ m = 1) : ∀ r ∈ w682062 p ζ, ∃ c : Fin m → ℤ_[p],
      r = ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * ζ ^ (i : ℕ) := by
  let f : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom
  have hle : w682062 p ζ ≤ (Polynomial.eval₂RingHom f ζ).range := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · refine ⟨Polynomial.C ⟨b, hb⟩, ?_⟩
      exact (Polynomial.eval₂_C _ _).trans rfl
  intro r hr
  obtain ⟨P, rfl⟩ := hle hr
  have hmo : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).Monic :=
    Polynomial.monic_X_pow_sub_one hm.ne'
  have hnd : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).natDegree = m := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have w795580 : (P %ₘ (Polynomial.X ^ m - 1)).natDegree < m := by
    have h1 := Polynomial.natDegree_modByMonic_lt P hmo (by
      intro h
      rw [h, Polynomial.natDegree_one] at hnd
      omega)
    rwa [hnd] at h1
  refine ⟨fun i => (P %ₘ (Polynomial.X ^ m - 1)).coeff i, ?_⟩
  have hP := Polynomial.modByMonic_add_div P (Polynomial.X ^ m - 1)
  have hz : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).eval₂ f ζ = 0 := by simp [w124710]
  have w000881 : Polynomial.eval₂ f ζ P = Polynomial.eval₂ f ζ (P %ₘ (Polynomial.X ^ m - 1)) := by
    conv_lhs => rw [← hP]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hz, zero_mul, add_zero]
  rw [Polynomial.coe_eval₂RingHom, w000881, Polynomial.eval₂_eq_sum_range' f w795580, Finset.sum_range]
  rfl

theorem w011323 (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ)
    (c : Fin m → ℤ_[p]) :
    ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * ζ ^ (i : ℕ) ∈ w682062 p ζ := by
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨_, (c i).2, rfl⟩)
  · exact Subring.subset_closure (Set.mem_insert _ _)

theorem w369310 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (f : ℕ → PadicAlgCl p) (c : ℝ)
    (hc : 0 < c) : (∀ k ∈ s, ‖f k‖ < c) → ‖∑ k ∈ s, f k‖ < c := by
  refine Finset.induction_on s (fun _ => by simpa using hc) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt
    (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem w725814 (p : ℕ) [Fact p.Prime] (π ζ : PadicAlgCl p) (e : ℕ) (he : 0 < e)
    (w601777 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖)
    (w666257 : ∀ r ∈ w682062 p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k)
    (R : Polynomial (PadicAlgCl p)) (hR : ∀ k, R.coeff k ∈ w682062 p ζ) (w795580 : R.natDegree < e)
    (h0 : R.eval π = 0) : R = 0 := by
  by_contra w713276
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn := w915740 p
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at w601777
    exact hpp.ne w601777
  have w133449 : 0 < ‖π‖ := norm_pos_iff.mpr w452736
  have w237831 : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) he.ne').mp (w601777 ▸ hpn)
  have w354342 : ∀ k, R.coeff k ≠ 0 → ∃ a : ℕ, ‖R.coeff k * π ^ k‖ = ‖π‖ ^ (e * a + k) := by
    intro k hk
    obtain ⟨a, ha⟩ := w666257 _ (hR k) hk
    exact ⟨a, by rw [norm_mul, norm_pow, ha, ← w601777, ← pow_mul, ← pow_add]⟩
  have hsum := Polynomial.eval_eq_sum_range' w795580 π
  have hS : ((Finset.range e).filter (fun k => R.coeff k ≠ 0)).Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra h
      exact w713276 (Polynomial.ext fun n =>
        by_contra fun hn => h ⟨n, by rwa [Polynomial.coeff_zero] at hn⟩)
    exact ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Polynomial.le_natDegree_of_ne_zero hk).trans_lt w795580), hk⟩⟩
  obtain ⟨w450000, w209474, hmax⟩ := Finset.exists_max_image _ (fun k => ‖R.coeff k * π ^ k‖) hS
  obtain ⟨w283881, w532320⟩ := Finset.mem_filter.mp w209474
  have hpos : 0 < ‖R.coeff w450000 * π ^ w450000‖ :=
    norm_pos_iff.mpr (mul_ne_zero w532320 (pow_ne_zero _ w452736))
  have hlt : ∀ k ∈ (Finset.range e).erase w450000, ‖R.coeff k * π ^ k‖ < ‖R.coeff w450000 * π ^ w450000‖ := by
    intro k hk
    obtain ⟨w657669, w759457⟩ := Finset.mem_erase.mp hk
    by_cases hc : R.coeff k = 0
    · rw [hc, zero_mul, norm_zero]
      exact hpos
    · have hle := hmax k (Finset.mem_filter.mpr ⟨w759457, hc⟩)
      refine lt_of_le_of_ne hle fun heq => w657669 ?_
      obtain ⟨a, ha⟩ := w354342 k hc
      obtain ⟨b, hb⟩ := w354342 w450000 w532320
      rw [ha, hb] at heq
      have h2 : e * a + k = e * b + w450000 := pow_right_injective₀ w133449 w237831.ne heq
      have h3 : (e * a + k) % e = (e * b + w450000) % e := by rw [h2]
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp w759457),
        Nat.mod_eq_of_lt (Finset.mem_range.mp w283881)] at h3
      exact h3
  have w220781 := w369310 p _ (fun k => R.coeff k * π ^ k) _ hpos hlt
  rw [hsum, ← Finset.add_sum_erase _ _ w283881] at h0
  have h4 := eq_neg_of_add_eq_zero_left h0
  rw [h4, norm_neg] at w220781
  exact lt_irrefl _ w220781

theorem w471720 (p : ℕ) [Fact p.Prime] (ζ π : PadicAlgCl p) (e : ℕ) (he : 0 < e)
    (s : Fin e → PadicAlgCl p) (hs : ∀ k, s k ∈ w682062 p ζ) :
    ∃ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ w682062 p ζ) ∧ U.natDegree < e ∧
      U.eval π = ∑ k : Fin e, s k * π ^ (k : ℕ) := by
  refine ⟨∑ k : Fin e, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ), fun n => ?_, ?_, ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine Subring.sum_mem _ fun k _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    exacts [hs k, zero_mem _]
  · by_cases h0 : (∑ k : Fin e, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ)) = 0
    · rw [h0, Polynomial.natDegree_zero]
      exact he
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.degree_sum_fin_lt s)
  · simp [Polynomial.eval_finsetSum]

theorem w107530 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (π : PadicAlgCl p) (hπ : π ∈ F) (e : ℕ) (he : 0 < e)
    (w601777 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖) (w107972 : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) (m : ℕ) (hm : 0 < m) (w124710 : ζ ^ m = 1)
    (hres : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ w682062 p ζ, ‖x - r‖ < 1) :
    ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ s : Fin e → PadicAlgCl p, (∀ k, s k ∈ w682062 p ζ) ∧
      x = ∑ k : Fin e, s k * π ^ (k : ℕ) := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn := w915740 p
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at w601777
    exact hpp.ne w601777
  have w133449 : 0 < ‖π‖ := norm_pos_iff.mpr w452736
  have w237831 : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) he.ne').mp (w601777 ▸ hpn)
  have w005585 := w028726 p F ζ hζ
  have hlift : ∀ z ∈ F, ‖z‖ ≤ 1 → ∃ r ∈ w682062 p ζ, ∃ w ∈ F, ‖w‖ ≤ 1 ∧ z = r + π * w := by
    intro z hz w922698
    obtain ⟨r, hr, hzr⟩ := hres z hz w922698
    have w418463 : z - r ∈ F := sub_mem hz (w005585 r hr)
    by_cases hd : z - r = 0
    · exact ⟨r, hr, 0, zero_mem F, by simp, by linear_combination hd⟩
    obtain ⟨n, hn⟩ := w107972 _ w418463 hd
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rcases k with _ | j
      · rw [hn] at hzr
        simp at hzr
      · refine ⟨r, hr, (z - r) / π, div_mem w418463 hπ, ?_, ?_⟩
        · rw [norm_div, hn, zpow_natCast, pow_succ, mul_div_assoc, div_self w133449.ne', mul_one]
          exact pow_le_one₀ (norm_nonneg _) w237831.le
        · rw [mul_div_cancel₀ _ w452736]
          ring
    · exfalso
      rw [hn, zpow_neg, zpow_natCast] at hzr
      exact absurd hzr (not_lt.mpr ((one_le_inv₀ (pow_pos w133449 k)).mpr
        (pow_le_one₀ (norm_nonneg _) w237831.le)))
  have w354342 : ∀ j : ℕ, ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ w682062 p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧ x = ∑ k ∈ Finset.range j, r k * π ^ k + π ^ j * z := by
    intro j
    induction j with
    | zero =>
      intro x hx hx1
      exact ⟨fun _ => 0, fun _ => zero_mem _, x, hx, hx1, by simp⟩
    | succ j ih =>
      intro x hx hx1
      obtain ⟨r, hr, z, hz, w922698, hxz⟩ := ih x hx hx1
      obtain ⟨w575353, hr0, w, hw, hw1, hzw⟩ := hlift z hz w922698
      refine ⟨fun k => if k = j then w575353 else r k, fun k => ?_, w, hw, hw1, ?_⟩
      · dsimp only
        split_ifs
        exacts [hr0, hr k]
      · have hs : ∑ k ∈ Finset.range j, (if k = j then w575353 else r k) * π ^ k =
            ∑ k ∈ Finset.range j, r k * π ^ k :=
          Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_range.mp hk).ne]
        beta_reduce
        rw [Finset.sum_range_succ, if_pos rfl, hs, hxz, hzw]
        ring
  have w344140 : π ^ e / (p : PadicAlgCl p) ∈ F := div_mem (pow_mem hπ e) (natCast_mem F p)
  have w810019 : ‖π ^ e / (p : PadicAlgCl p)‖ = 1 := by
    rw [norm_div, norm_pow, w601777, div_self hpp.ne']
  have hbase : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ w682062 p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧ x = ∑ k ∈ Finset.range e, r k * π ^ k + p * z := by
    intro x hx hx1
    obtain ⟨r, hr, z, hz, w922698, hxz⟩ := w354342 e x hx hx1
    refine ⟨r, hr, π ^ e / p * z, mul_mem w344140 hz, ?_, ?_⟩
    · rw [norm_mul, w810019, one_mul]
      exact w922698
    · rw [hxz]
      congr 1
      rw [← mul_assoc, mul_div_cancel₀ _ hp0]
  have hN : ∀ N : ℕ, ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ w682062 p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧
        x = ∑ k ∈ Finset.range e, r k * π ^ k + (p : PadicAlgCl p) ^ N * z := by
    intro N
    induction N with
    | zero =>
      intro x hx hx1
      exact ⟨fun _ => 0, fun _ => zero_mem _, x, hx, hx1, by simp⟩
    | succ N ih =>
      intro x hx hx1
      obtain ⟨r, hr, z, hz, w922698, hxz⟩ := ih x hx hx1
      obtain ⟨r', hr', z', hz', w050641, w808970⟩ := hbase z hz w922698
      refine ⟨fun k => r k + (p : PadicAlgCl p) ^ N * r' k,
        fun k => add_mem (hr k) (mul_mem (pow_mem (natCast_mem _ p) N) (hr' k)),
        z', hz', w050641, ?_⟩
      have hs : ∑ k ∈ Finset.range e, (r k + (p : PadicAlgCl p) ^ N * r' k) * π ^ k =
          ∑ k ∈ Finset.range e, r k * π ^ k +
            (p : PadicAlgCl p) ^ N * ∑ k ∈ Finset.range e, r' k * π ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      beta_reduce
      rw [hs, hxz, w808970]
      ring
  let g : (Fin e → Fin m → ℤ_[p]) → PadicAlgCl p := fun c => ∑ k : Fin e,
    (∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c k i : ℚ_[p]) * ζ ^ (i : ℕ)) * π ^ (k : ℕ)
  have hcont : Continuous g := by
    have hf : Continuous fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) (x : ℚ_[p]) :=
      (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
    exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ =>
      (hf.comp ((continuous_apply i).comp (continuous_apply k))).mul continuous_const).mul
        continuous_const
  have hclosed : IsClosed (Set.range g) := (isCompact_range hcont).isClosed
  intro x hx hx1
  have hmem : x ∈ closure (Set.range g) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, w325738⟩ := exists_pow_lt_of_lt_one hε hpn
    obtain ⟨r, hr, z, hz, w922698, hxz⟩ := hN N x hx hx1
    choose c hc using fun k : Fin e => w603583 p ζ m hm w124710 (r k) (hr k)
    refine ⟨g c, ⟨c, rfl⟩, ?_⟩
    have w783857 : g c = ∑ k ∈ Finset.range e, r k * π ^ k := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp only [hc k]
    rw [dist_eq_norm, w783857, hxz, add_sub_cancel_left, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) N) w922698) w325738
  rw [hclosed.closure_eq] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨fun k => ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c k i : ℚ_[p]) * ζ ^ (i : ℕ),
    fun k => w011323 p ζ m (c k), rfl⟩

theorem w377529 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (π : PadicAlgCl p) (hπ : π ∈ F) (e : ℕ) (he : 0 < e)
    (w601777 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖) (w107972 : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) (m : ℕ) (hm : 0 < m) (w527694 : ¬ p ∣ m) (w124710 : ζ ^ m = 1)
    (hres : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ w682062 p ζ, ‖x - r‖ < 1)
    (w666257 : ∀ r ∈ w682062 p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k) :
    ∃ u : Polynomial (PadicAlgCl p), Frame p F e m ζ π u := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have hrep := w107530 p F π hπ e he w601777 w107972 ζ hζ m hm w124710 hres
  have w344140 : π ^ e / (p : PadicAlgCl p) ∈ F := div_mem (pow_mem hπ e) (natCast_mem F p)
  have w810019 : ‖π ^ e / (p : PadicAlgCl p)‖ = 1 := by
    rw [norm_div, norm_pow, w601777, div_self hpp.ne']
  obtain ⟨s, hs, w336925⟩ := hrep _ w344140 w810019.le
  obtain ⟨u, hu, hud, w219420⟩ := w471720 p ζ π e he s hs
  have w544724 : π ^ e = (p : PadicAlgCl p) * u.eval π := by
    rw [w219420, ← w336925]
    exact (mul_div_cancel₀ _ hp0).symm
  refine ⟨u, he, hm, w527694, w124710, hζ, hπ, hu, hud, w544724, by rw [w219420, ← w336925, w810019], ?_, ?_, w107972⟩
  · intro x hx hx1
    obtain ⟨s', hs', hx'⟩ := hrep x hx hx1
    obtain ⟨U, hU, -, w494636⟩ := w471720 p ζ π e he s' hs'
    exact ⟨U, hU, hx'.trans w494636.symm⟩
  · intro G hG w736210
    obtain ⟨f, w388461⟩ : ∃ f : Polynomial (PadicAlgCl p),
        f = Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u := ⟨_, rfl⟩
    rw [← w388461]
    have hfe : f.eval π = 0 := by
      rw [w388461]
      simp [w544724]
    have hcs : ∀ P : Polynomial (PadicAlgCl p), (∀ k, P.coeff k ∈ w682062 p ζ) →
        (↑P.coeffs : Set (PadicAlgCl p)) ⊆ w682062 p ζ := by
      intro P hP c hc
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact hP n
    have w860469 : ∀ k, f.coeff k ∈ w682062 p ζ := by
      intro k
      rw [w388461, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
      refine sub_mem ?_ (mul_mem (natCast_mem _ p) (hu k))
      split_ifs
      exacts [one_mem _, zero_mem _]
    have w572627 : f.natDegree = e := by
      rw [w388461, Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X_pow]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hud
    have hfm : f.Monic := by
      show f.leadingCoeff = 1
      rw [Polynomial.leadingCoeff, w572627, w388461, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hud, mul_zero, sub_zero]
    have w143643 := hcs f w860469
    have w114023 := hcs G hG
    have w778739 : (f.toSubring (w682062 p ζ) w143643).Monic := (Polynomial.monic_toSubring _ _ _).mpr hfm
    have w554030 := Polynomial.modByMonic_add_div (G.toSubring (w682062 p ζ) w114023)
      (f.toSubring (w682062 p ζ) w143643)
    have w428092 := congrArg (Polynomial.map (w682062 p ζ).subtype) w554030
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_toSubring,
      Polynomial.map_toSubring] at w428092
    have w797648 : ∀ k, (Polynomial.map (w682062 p ζ).subtype
        (G.toSubring (w682062 p ζ) w114023 %ₘ f.toSubring (w682062 p ζ) w143643)).coeff k ∈ w682062 p ζ := by
      intro k
      rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    have w528665 : (Polynomial.map (w682062 p ζ).subtype
        (G.toSubring (w682062 p ζ) w114023 %ₘ f.toSubring (w682062 p ζ) w143643)).natDegree < e := by
      rw [Polynomial.natDegree_map_eq_of_injective (w682062 p ζ).subtype_injective]
      have h1 := Polynomial.natDegree_modByMonic_lt (G.toSubring (w682062 p ζ) w114023) w778739 (by
        intro h
        have h2 := congrArg Polynomial.natDegree h
        rw [Polynomial.natDegree_toSubring, w572627, Polynomial.natDegree_one] at h2
        omega)
      rwa [Polynomial.natDegree_toSubring, w572627] at h1
    have hSc : ∀ k, (Polynomial.map (w682062 p ζ).subtype
        (G.toSubring (w682062 p ζ) w114023 /ₘ f.toSubring (w682062 p ζ) w143643)).coeff k ∈ w682062 p ζ := by
      intro k
      rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    generalize Polynomial.map (w682062 p ζ).subtype
      (G.toSubring (w682062 p ζ) w114023 %ₘ f.toSubring (w682062 p ζ) w143643) = R at w428092 w797648 w528665
    generalize Polynomial.map (w682062 p ζ).subtype
      (G.toSubring (w682062 p ζ) w114023 /ₘ f.toSubring (w682062 p ζ) w143643) = S at w428092 hSc
    have w221876 : R.eval π = 0 := by
      have h5 := congrArg (Polynomial.eval π) w428092
      rw [Polynomial.eval_add, Polynomial.eval_mul, hfe, zero_mul, add_zero, w736210] at h5
      exact h5
    have hR := w725814 p π ζ e he w601777 w666257 R w797648 w528665 w221876
    refine ⟨S, hSc, ?_⟩
    rw [← w428092, hR, zero_add]

theorem w113295 {p : ℕ} [Fact p.Prime] {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m)
    (w124710 : ζ ^ m = 1) : ∀ r ∈ w682062 p ζ, ‖r‖ ≤ 1 := by
  have hζ : ‖ζ‖ = 1 := by
    have h : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, w124710, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  intro r hr
  unfold w682062 at hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨b, hb, rfl⟩
    · exact hζ.le
    · rw [norm_algebraMap']
      exact hb
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (PadicAlgCl.isNonarchimedean p x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy =>
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))

theorem w995395 {p : ℕ} [Fact p.Prime] (P : Polynomial (PadicAlgCl p)) (n : ℕ)
    (hP : ∀ k, ‖P.coeff k‖ ≤ 1) (w773064 : ∀ k < n, P.coeff k = 0) (x : PadicAlgCl p)
    (hx : ‖x‖ ≤ 1) : ‖P.eval x‖ ≤ ‖x‖ ^ n := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (pow_nonneg (norm_nonneg _) _) ?_
  intro k _
  by_cases hk : k < n
  · rw [w773064 k hk, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    calc ‖P.coeff k‖ * ‖x‖ ^ k ≤ 1 * ‖x‖ ^ k :=
          mul_le_mul_of_nonneg_right (hP k) (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ k := one_mul _
      _ ≤ ‖x‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hx (not_lt.1 hk)

theorem w992887 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (G H : Polynomial (PadicAlgCl p)) (n : ℕ)
    (hG : ∀ k, G.coeff k ∈ w682062 p ζ) (hH : ∀ k, H.coeff k ∈ w682062 p ζ)
    (w875819 : Polynomial.X ^ n ∣ G) (w691000 : Polynomial.X ^ n ∣ H) (hGH : G.eval π = H.eval π) :
    ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
      ‖(p : PadicAlgCl p)‖ *
        ‖(e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π‖ * ‖π‖ ^ n := by
  obtain ⟨he, hm, -, w124710, -, -, hu, -, w601777, hu1, -, w157548, -⟩ := hF
  have hR := w113295 hm w124710
  have w058356 : ∀ k, (G - H).coeff k ∈ w682062 p ζ := fun k => by
    rw [Polynomial.coeff_sub]
    exact Subring.sub_mem _ (hG k) (hH k)
  have hD0 : (G - H).eval π = 0 := by rw [Polynomial.eval_sub, hGH, sub_self]
  obtain ⟨S, hS, w868476⟩ := w157548 (G - H) w058356 hD0
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have w237831 : ‖π‖ < 1 := by
    have h : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, w601777, norm_mul, hu1, mul_one]
    by_contra hc
    have := one_le_pow₀ (n := e) (not_lt.1 hc)
    rw [h] at this
    exact absurd hp1 (not_lt.2 this)
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hXE : ¬ Polynomial.X ∣ (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul]
    simp only [he.ne, ↓reduceIte, zero_sub, neg_eq_zero]
    intro h
    have hc0 : u.coeff 0 = 0 := (mul_eq_zero.1 h).resolve_left hp0
    have hle := w995395 u 1 (fun k => hR _ (hu k))
      (fun k hk => by rw [Nat.lt_one_iff.1 hk]; exact hc0) π w237831.le
    rw [hu1, pow_one] at hle
    exact absurd w237831 (not_lt.2 hle)
  have hXD : Polynomial.X ^ n ∣ G - H := dvd_sub w875819 w691000
  rw [w868476] at hXD
  have w356625 : Polynomial.X ^ n ∣ S :=
    Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X n hXE hXD
  have w886785 : ‖S.eval π‖ ≤ ‖π‖ ^ n :=
    w995395 S n (fun k => hR _ (hS k)) (Polynomial.X_pow_dvd_iff.1 w356625) π w237831.le
  have w076856 : (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u).eval π = 0 := by
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, w601777, sub_self]
  have w502783 : π * π ^ (e - 1) = π ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
  have h3 : π * (Polynomial.derivative u).eval π / u.eval π * u.eval π =
      π * (Polynomial.derivative u).eval π := div_mul_cancel₀ _ hu0
  have key : π * (Polynomial.derivative
      (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u)).eval π =
      (p : PadicAlgCl p) * u.eval π *
        ((e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (e : PadicAlgCl p) * w502783 + (e : PadicAlgCl p) * w601777 +
      (p : PadicAlgCl p) * h3
  have hlhs : π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π =
      π * (Polynomial.derivative (G - H)).eval π := by
    rw [Polynomial.derivative_sub, Polynomial.eval_sub, mul_sub]
  rw [hlhs, w868476, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, w076856, zero_mul, add_zero, ← mul_assoc, key, norm_mul, norm_mul,
    norm_mul, hu1, mul_one]
  exact mul_le_mul_of_nonneg_left w886785 (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem w399910 {R : Type*} [CommRing R] (S : Subring R) (f g : Polynomial R)
    (hf : ∀ k, f.coeff k ∈ S) (hg : ∀ k, g.coeff k ∈ S) : ∀ k, (f * g).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun i _ => S.mul_mem (hf _) (hg _)

theorem w298234 {R : Type*} [CommRing R] (S : Subring R) (f g : Polynomial R)
    (hf : ∀ k, f.coeff k ∈ S) (hg : ∀ k, g.coeff k ∈ S) : ∀ k, (f + g).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem w658915 {R : Type*} [CommRing R] (S : Subring R) (j : ℕ) :
    ∀ k, (Polynomial.X ^ j : Polynomial R).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem w511545 {R : Type*} [CommRing R] (S : Subring R) (a : R) (ha : a ∈ S) :
    ∀ k, (Polynomial.C a).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact S.zero_mem

theorem w898300 (p : ℕ) [Fact p.Prime] :
    0 < ‖(p : PadicAlgCl p)‖ ∧ ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(p : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [h]
  refine ⟨norm_pos_iff.mpr ?_, Padic.norm_p_lt_one⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem w256692 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) :
    π ≠ 0 ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨he, -, -, -, -, -, -, -, w601777, hu1, -⟩ := hF
  obtain ⟨hp0, hp1⟩ := w898300 p
  have hn : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, w601777, norm_mul, hu1, mul_one]
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at hn
    exact hp0.ne hn
  refine ⟨w452736, norm_pos_iff.mpr w452736, ?_, hn⟩
  by_contra hc
  have := one_le_pow₀ (n := e) (not_lt.mp hc)
  linarith

theorem w115681 {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {i j : ℕ} (h : r ^ j ≤ r ^ i) :
    i ≤ j :=
  (pow_le_pow_iff_right_of_lt_one₀ h0 h1).mp h

theorem w832898 {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (c : ℝ) : ∃ N : ℕ, c * r ^ N ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : (0:ℝ) < |c| + 1)) h1
  refine ⟨N, ?_⟩
  have hc : c ≤ |c| := le_abs_self c
  have hrN : 0 ≤ r ^ N := by positivity
  calc c * r ^ N ≤ |c| * r ^ N := mul_le_mul_of_nonneg_right hc hrN
    _ ≤ (|c| + 1) * (|c| + 1)⁻¹ := by
        apply mul_le_mul (by linarith) hN.le hrN (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem w316463 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) :
    (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π ≠ 0 := by
  obtain ⟨w452736, -, -, -⟩ := w256692 p F e m ζ π u hF
  obtain ⟨he, -, -, -, -, -, hu, w795580, w601777, hu1, -, hmul, -⟩ := hF
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  intro hγ
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  set E : Polynomial (PadicAlgCl p) :=
    Polynomial.X ^ (k + 1) - Polynomial.C (p : PadicAlgCl p) * u with hE
  have w744559 : E.natDegree = k + 1 := by
    rw [hE, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) w795580
  have w131366 : ∀ j, E.coeff j ∈ w682062 p ζ := by
    intro j
    rw [hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact (w682062 p ζ).sub_mem (w658915 (w682062 p ζ) (k + 1) j)
      ((w682062 p ζ).mul_mem (natCast_mem _ p) (hu j))
  have w058356 : ∀ j, (Polynomial.derivative E).coeff j ∈ w682062 p ζ := by
    intro j
    rw [Polynomial.coeff_derivative]
    exact (w682062 p ζ).mul_mem (w131366 _) ((w682062 p ζ).add_mem (natCast_mem _ j) (w682062 p ζ).one_mem)
  have w755036 : π * (Polynomial.derivative E).eval π = 0 := by
    have h1 : π * (Polynomial.derivative E).eval π =
        (k + 1 : PadicAlgCl p) * π ^ (k + 1) - p * π * (Polynomial.derivative u).eval π := by
      rw [hE, Polynomial.derivative_sub, Polynomial.derivative_X_pow_succ,
        Polynomial.derivative_C_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [h1]
    have h2 : (p : PadicAlgCl p) = π ^ (k + 1) / u.eval π := by
      rw [w601777]; field_simp
    rw [h2]
    have h3 : ((↑(k + 1) : ℕ) : PadicAlgCl p) = π * (Polynomial.derivative u).eval π / u.eval π :=
      sub_eq_zero.mp hγ
    push_cast at h3
    rw [h3]
    field_simp
    ring
  have w739702 : (Polynomial.derivative E).eval π = 0 := by
    rcases mul_eq_zero.mp w755036 with h | h
    · exact absurd h w452736
    · exact h
  obtain ⟨S, -, hS⟩ := hmul _ w058356 w739702
  have hD0 : Polynomial.derivative E ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => Polynomial.coeff q k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have w348608 : E.coeff (k + 1) = 1 := by
      rw [hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt w795580, mul_zero, sub_zero]
    rw [w348608, one_mul] at hc
    exact (Nat.cast_add_one_ne_zero k) hc
  have w076856 : E ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at w744559
    omega
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact hD0 hS
  have hlt := Polynomial.natDegree_derivative_lt (p := E) (by omega)
  rw [hS, Polynomial.natDegree_mul w076856 hS0] at hlt
  omega

theorem w777097 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) :
    ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ w682062 p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 := by
  obtain ⟨w452736, w133449, -, -⟩ := w256692 p F e m ζ π u hF
  obtain ⟨-, -, -, -, -, w260178, -, -, -, -, w354342, -, w107972⟩ := hF
  obtain ⟨n, hn⟩ := w107972 x hx hx0
  have w191572 : π ^ n ∈ F := by
    rcases n with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem w260178 k
    · rw [zpow_negSucc]
      exact inv_mem (pow_mem w260178 _)
  have w333658 : π ^ n ≠ 0 := zpow_ne_zero n w452736
  have hy : ‖x / π ^ n‖ = 1 := by
    rw [norm_div, norm_zpow, hn, div_self (zpow_ne_zero n w133449.ne')]
  obtain ⟨U, hU, w494636⟩ := w354342 (x / π ^ n) (div_mem hx w191572) hy.le
  refine ⟨(n, U), hU, ?_, ?_⟩
  · show x = π ^ n * U.eval π
    rw [← w494636, mul_div_cancel₀ _ w333658]
  · show ‖U.eval π‖ = 1
    rw [← w494636, hy]

theorem w266834 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (w528902 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ w682062 p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) (N : ℕ) (hN : ‖x‖ * ‖π‖ ^ N ≤ 1) :
    ∃ P : Polynomial (PadicAlgCl p), ∃ j : ℕ, (∀ k, P.coeff k ∈ w682062 p ζ) ∧
      Polynomial.X ^ j ∣ P ∧ P.eval π = π ^ N * x ∧ ‖π‖ ^ j = ‖x‖ * ‖π‖ ^ N ∧
      π * (Polynomial.derivative P).eval π = π ^ N * x * ((N : PadicAlgCl p) + γ * l x) := by
  obtain ⟨w452736, w133449, w237831, -⟩ := w256692 p F e m ζ π u hF
  obtain ⟨⟨n, U⟩, hU, hxU, w721042, w246520⟩ := hl x hx hx0
  simp only at hU hxU w721042 w246520
  have w416294 : U.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at w721042
    exact zero_ne_one w721042
  have hxn : ‖x‖ = ‖π‖ ^ n := by rw [hxU, norm_mul, norm_zpow, w721042, mul_one]
  have hnN : 0 ≤ n + N := by
    have h1 : ‖π‖ ^ (n + N) ≤ ‖π‖ ^ (0 : ℤ) := by
      rw [zpow_add₀ w133449.ne', zpow_natCast, ← hxn, zpow_zero]
      exact hN
    exact (zpow_le_zpow_iff_right_of_lt_one₀ w133449 w237831).mp h1
  set j := (n + N).toNat with hj
  have w261566 : (j : ℤ) = n + N := Int.toNat_of_nonneg hnN
  have hpj : π ^ j = π ^ N * π ^ n := by
    rw [← zpow_natCast, w261566, zpow_add₀ w452736, zpow_natCast, mul_comm]
  have w944704 : ‖π‖ ^ j = ‖x‖ * ‖π‖ ^ N := by
    rw [← norm_pow, hpj, norm_mul, norm_pow, norm_zpow, hxn, mul_comm]
  have w706711 : (j : PadicAlgCl p) = (N : PadicAlgCl p) + (n : PadicAlgCl p) := by
    have : ((j : ℤ) : PadicAlgCl p) = ((n + N : ℤ) : PadicAlgCl p) := by rw [w261566]
    push_cast at this
    rw [this, add_comm]
  refine ⟨Polynomial.X ^ j * U, j, w399910 _ _ _ (w658915 _ j) hU,
    dvd_mul_right _ _, ?_, w944704, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hpj, hxU]
    ring
  · have hD : π * (Polynomial.derivative (Polynomial.X ^ j * U)).eval π =
        (j : PadicAlgCl p) * π ^ j * U.eval π + π ^ j * (π * (Polynomial.derivative U).eval π) := by
      rw [Polynomial.derivative_mul]
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0]
        simp
      · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hi, Polynomial.derivative_X_pow_succ]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        push_cast
        ring
    rw [hD, w246520, w706711, hxU, hpj]
    field_simp
    ring

theorem w639583 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (w528902 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ w682062 p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (w359813 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ w682062 p ζ) →
      (∀ k, H.coeff k ∈ w682062 p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (x : PadicAlgCl p) (hx : x ∈ F) (G : Polynomial (PadicAlgCl p)) (N K : ℕ)
    (hG : ∀ k, G.coeff k ∈ w682062 p ζ) (hGK : Polynomial.X ^ K ∣ G) (w415612 : G.eval π = π ^ N * x)
    (hxK : ‖x‖ * ‖π‖ ^ N ≤ ‖π‖ ^ K) :
    ‖π * (Polynomial.derivative G).eval π - π ^ N * x * ((N : PadicAlgCl p) + γ * l x)‖ ≤
      ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ K := by
  obtain ⟨-, w133449, w237831, -⟩ := w256692 p F e m ζ π u hF
  by_cases hx0 : x = 0
  · subst hx0
    have h := w359813 G 0 K hG (fun k => by simp [(w682062 p ζ).zero_mem]) hGK (dvd_zero _)
      (by rw [w415612]; simp)
    simpa using h
  · obtain ⟨P, j, hP, w855329, hPe, hjn, w883164⟩ := w266834 p F e m ζ π u hF γ w528902 l hl x hx hx0 N
      (hxK.trans (pow_le_one₀ w133449.le w237831.le))
    have hKj : K ≤ j := w115681 w133449 w237831 (by rw [hjn]; exact hxK)
    have h := w359813 G P K hG hP hGK ((pow_dvd_pow _ hKj).trans w855329) (by rw [w415612, hPe])
    rw [w883164] at h
    exact h

theorem w517451 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (w528902 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ w682062 p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (w359813 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ w682062 p ζ) →
      (∀ k, H.coeff k ∈ w682062 p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (a : PadicAlgCl p) (ha : a ∈ F) (b : PadicAlgCl p) (hb : b ∈ F) (ha0 : a ≠ 0)
    (w055743 : b ≠ 0) : ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨w452736, w133449, w237831, -⟩ := w256692 p F e m ζ π u hF
  obtain ⟨N, hN⟩ := w832898 w133449 w237831 (max ‖a‖ ‖b‖)
  have w984532 : ‖a‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN
  have w285842 : ‖b‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN
  obtain ⟨w563048, i, hPa, w614077, w651811, hi, w891591⟩ :=
    w266834 p F e m ζ π u hF γ w528902 l hl a ha ha0 N w984532
  obtain ⟨w497977, j, hPb, w587083, w417517, hj, w727929⟩ :=
    w266834 p F e m ζ π u hF γ w528902 l hl b hb w055743 N w285842
  have h := w639583 p F e m ζ π u hF γ w528902 l hl w359813 (a * b) (F.mul_mem ha hb) (w563048 * w497977)
    (N + N) (i + j) (w399910 _ _ _ hPa hPb)
    (by rw [pow_add]; exact mul_dvd_mul w614077 w587083)
    (by rw [Polynomial.eval_mul, w651811, w417517]; ring)
    (le_of_eq (by rw [pow_add, pow_add, hi, hj, norm_mul]; ring))
  have hD : π * (Polynomial.derivative (w563048 * w497977)).eval π =
      (π * (Polynomial.derivative w563048).eval π) * w497977.eval π +
        w563048.eval π * (π * (Polynomial.derivative w497977).eval π) := by
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul]
    ring
  have hE : π * (Polynomial.derivative (w563048 * w497977)).eval π -
      π ^ (N + N) * (a * b) * (((N + N : ℕ) : PadicAlgCl p) + γ * l (a * b)) =
      -(π ^ (N + N) * a * b * γ * (l (a * b) - l a - l b)) := by
    rw [hD, w891591, w727929, w651811, w417517]
    push_cast
    ring
  rw [hE, norm_neg] at h
  have hM : 0 < ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ := by
    have := norm_pos_iff.mpr ha0
    have := norm_pos_iff.mpr w055743
    have := norm_pos_iff.mpr w528902
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ * ‖l (a * b) - l a - l b‖
      = ‖π ^ (N + N) * a * b * γ * (l (a * b) - l a - l b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ (i + j) := h
    _ = ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ * ‖(p : PadicAlgCl p)‖ := by
        rw [pow_add, pow_add, hi, hj]
        ring

theorem w870581 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (w528902 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ w682062 p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (w359813 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ w682062 p ζ) →
      (∀ k, H.coeff k ∈ w682062 p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (a : PadicAlgCl p) (ha : a ∈ F) (b : PadicAlgCl p) (hb : b ∈ F) :
    ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
  obtain ⟨w452736, w133449, w237831, -⟩ := w256692 p F e m ζ π u hF
  have hp0 := (w898300 p).1
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add, zero_mul, sub_zero, sub_self, norm_zero]
    positivity
  by_cases w055743 : b = 0
  · subst w055743
    simp only [add_zero, zero_mul, sub_self, norm_zero]
    positivity
  obtain ⟨N, hN⟩ := w832898 w133449 w237831 (max ‖a‖ ‖b‖)
  have w984532 : ‖a‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN
  have w285842 : ‖b‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN
  obtain ⟨w563048, i, hPa, w614077, w651811, hi, w891591⟩ :=
    w266834 p F e m ζ π u hF γ w528902 l hl a ha ha0 N w984532
  obtain ⟨w497977, j, hPb, w587083, w417517, hj, w727929⟩ :=
    w266834 p F e m ζ π u hF γ w528902 l hl b hb w055743 N w285842
  have w159613 : ‖π‖ ^ min i j = max ‖a‖ ‖b‖ * ‖π‖ ^ N := by
    rw [max_mul_of_nonneg _ _ (by positivity), ← hi, ← hj]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_left (pow_le_pow_of_le_one w133449.le w237831.le h)]
    · rw [min_eq_right h, max_eq_right (pow_le_pow_of_le_one w133449.le w237831.le h)]
  have h := w639583 p F e m ζ π u hF γ w528902 l hl w359813 (a + b) (F.add_mem ha hb) (w563048 + w497977)
    N (min i j) (w298234 _ _ _ hPa hPb)
    (dvd_add ((pow_dvd_pow _ (min_le_left i j)).trans w614077)
      ((pow_dvd_pow _ (min_le_right i j)).trans w587083))
    (by rw [Polynomial.eval_add, w651811, w417517]; ring)
    (by
      rw [w159613]
      exact mul_le_mul_of_nonneg_right (PadicAlgCl.isNonarchimedean p a b) (by positivity))
  have hE : π * (Polynomial.derivative (w563048 + w497977)).eval π -
      π ^ N * (a + b) * ((N : PadicAlgCl p) + γ * l (a + b)) =
      -(π ^ N * γ * ((a + b) * l (a + b) - a * l a - b * l b)) := by
    rw [Polynomial.derivative_add, Polynomial.eval_add, mul_add, w891591, w727929]
    ring
  rw [hE, norm_neg, w159613] at h
  have hM : 0 < ‖π‖ ^ N * ‖γ‖ := by
    have := norm_pos_iff.mpr w528902
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖π‖ ^ N * ‖γ‖ * ‖(a + b) * l (a + b) - a * l a - b * l b‖
      = ‖π ^ N * γ * ((a + b) * l (a + b) - a * l a - b * l b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * (max ‖a‖ ‖b‖ * ‖π‖ ^ N) := h
    _ = ‖π‖ ^ N * ‖γ‖ * (‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) := by ring

theorem w864278 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (w528902 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ w682062 p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (hγ : γ = (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π)
    (w359813 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ w682062 p ζ) →
      (∀ k, H.coeff k ∈ w682062 p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n) :
    ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨w452736, w133449, w237831, w601777⟩ := w256692 p F e m ζ π u hF
  obtain ⟨hp0, hp1⟩ := w898300 p
  have hF' := hF
  obtain ⟨he, -, -, -, -, -, hu, -, w724147, hu1, -⟩ := hF'
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hpne : (p : PadicAlgCl p) ≠ 0 := norm_pos_iff.mp hp0
  obtain ⟨P, j, hP, w855329, hPe, hjn, w883164⟩ := w266834 p F e m ζ π u hF γ w528902 l hl p
    (IntermediateField.natCast_mem F p) hpne 0 (by rw [pow_zero, mul_one]; exact hp1.le)
  rw [pow_zero, mul_one] at hjn
  rw [pow_zero, one_mul] at hPe w883164
  have w977828 : e ≤ j := w115681 w133449 w237831 (by rw [hjn, w601777])
  have h := w359813 (P * u) (Polynomial.X ^ e) e (w399910 _ _ _ hP hu)
    (w658915 _ e) (dvd_mul_of_dvd_left ((pow_dvd_pow _ w977828).trans w855329) _) dvd_rfl
    (by rw [Polynomial.eval_mul, hPe, Polynomial.eval_pow, Polynomial.eval_X, w724147])
  have hXe : π * (Polynomial.derivative (Polynomial.X ^ e)).eval π = e * π ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [Polynomial.derivative_X_pow_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast
    ring
  have hE : π * (Polynomial.derivative (P * u)).eval π -
      π * (Polynomial.derivative (Polynomial.X ^ e)).eval π =
      (p : PadicAlgCl p) * u.eval π * γ * (l p - 1) := by
    rw [hXe, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hPe, w724147]
    have w750152 : π * ((Polynomial.derivative P).eval π * u.eval π) =
        (π * (Polynomial.derivative P).eval π) * u.eval π := by ring
    rw [mul_add, w750152, w883164]
    simp only [Nat.cast_zero, zero_add]
    rw [hγ]
    field_simp
    ring
  rw [hE, w601777] at h
  have hM : 0 < ‖(p : PadicAlgCl p)‖ * ‖γ‖ := by
    have := norm_pos_iff.mpr w528902
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖l p - 1‖
      = ‖(p : PadicAlgCl p) * u.eval π * γ * (l p - 1)‖ := by
        simp only [norm_mul, hu1, mul_one]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖(p : PadicAlgCl p)‖ := h

theorem w214815 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (w528902 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ w682062 p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (w359813 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ w682062 p ζ) →
      (∀ k, H.coeff k ∈ w682062 p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n) (b : ℚ_[p]) (hb : ‖b‖ = 1) :
    ‖l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  set x := algebraMap ℚ_[p] (PadicAlgCl p) b with w099048
  have hx1 : ‖x‖ = 1 := by rw [w099048, ← hb]; exact PadicAlgCl.norm_extends p b
  have hxR : x ∈ w682062 p ζ :=
    Subring.subset_closure (Set.mem_insert_of_mem _ ⟨b, le_of_eq hb, rfl⟩)
  have h := w639583 p F e m ζ π u hF γ w528902 l hl w359813 x (F.algebraMap_mem b)
    (Polynomial.C x) 0 0 (w511545 _ x hxR) (by rw [pow_zero]; exact one_dvd _)
    (by rw [Polynomial.eval_C, pow_zero, one_mul]) (by rw [hx1, pow_zero, mul_one])
  have hE : π * (Polynomial.derivative (Polynomial.C x)).eval π -
      π ^ 0 * x * (((0 : ℕ) : PadicAlgCl p) + γ * l x) = -(x * γ * l x) := by
    rw [Polynomial.derivative_C]
    simp only [Polynomial.eval_zero, mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add,
      zero_sub]
    ring
  rw [hE, norm_neg, pow_zero, mul_one] at h
  have hM : 0 < ‖γ‖ := norm_pos_iff.mpr w528902
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖γ‖ * ‖l x‖ = ‖x * γ * l x‖ := by simp only [norm_mul, hx1, one_mul]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ := h
    _ = ‖γ‖ * ‖(p : PadicAlgCl p)‖ := mul_comm _ _

theorem w773345 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u)
    (w359813 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ w682062 p ζ) →
      (∀ k, H.coeff k ∈ w682062 p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ *
          ‖(e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π‖ * ‖π‖ ^ n) :
    ∃ l : PadicAlgCl p → PadicAlgCl p, w767388 p F l := by
  have hrep := w777097 p F e m ζ π u hF
  have w528902 := w316463 p F e m ζ π u hF
  set γ := (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π with hγ
  obtain ⟨l, w004168⟩ : ∃ l : PadicAlgCl p → PadicAlgCl p, l = fun x =>
      if h : x ∈ F ∧ x ≠ 0 then
        (((Classical.choose (hrep x h.1 h.2)).1 : PadicAlgCl p) +
          π * (Polynomial.derivative (Classical.choose (hrep x h.1 h.2)).2).eval π /
            (Classical.choose (hrep x h.1 h.2)).2.eval π) / γ
      else 0 := ⟨_, rfl⟩
  have hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ w682062 p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π := by
    intro x hx hx0
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hrep x hx hx0)
    refine ⟨_, h1, h2, h3, ?_⟩
    rw [w004168]
    dsimp only
    rw [dif_pos ⟨hx, hx0⟩, mul_div_cancel₀ _ w528902]
  refine ⟨l, fun a ha b hb ha0 w055743 => ?_, fun a ha b hb => ?_, ?_, fun b hb => ?_⟩
  · exact w517451 p F e m ζ π u hF γ w528902 l hl w359813 a ha b hb ha0 w055743
  · exact w870581 p F e m ζ π u hF γ w528902 l hl w359813 a ha b hb
  · exact w864278 p F e m ζ π u hF γ w528902 l hl hγ w359813
  · exact w214815 p F e m ζ π u hF γ w528902 l hl w359813 b hb

theorem w550962 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem w107655 {p : ℕ} [Fact p.Prime] (x y z : PadicAlgCl p) {c : ℝ} (hx : ‖x‖ ≤ c)
    (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ c) : ‖x + y + z‖ ≤ c :=
  (w550962 _ _).trans (max_le ((w550962 _ _).trans (max_le hx hy)) hz)

theorem w057156 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : w767388 p F l) : ‖l 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have h := hl.1 1 F.one_mem 1 F.one_mem one_ne_zero one_ne_zero
  rwa [mul_one, sub_self, zero_sub, norm_neg] at h

theorem w030358 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : w767388 p F l) {a b : PadicAlgCl p} (ha : a ∈ F)
    (hb : b ∈ F) (w350689 : ‖a‖ ≤ 1) (hb1 : ‖b‖ ≤ 1) (w789970 : ‖a * l a‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hbl : ‖b * l b‖ ≤ ‖(p : PadicAlgCl p)‖) : ‖a * b * l (a * b)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, zero_mul, norm_zero]
    exact norm_nonneg _
  by_cases w055743 : b = 0
  · rw [w055743, mul_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  have hE := hl.1 a ha b hb ha0 w055743
  have e : a * b * l (a * b) =
      b * (a * l a) + a * (b * l b) + a * b * (l (a * b) - l a - l b) := by ring
  rw [e]
  refine w107655 _ _ _ ?_ ?_ ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb1).trans w789970
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) w350689).trans hbl
  · rw [norm_mul, norm_mul]
    have hab : ‖a‖ * ‖b‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) w350689).trans hb1
    exact (mul_le_of_le_one_left (norm_nonneg _) hab).trans hE

theorem w355370 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : w767388 p F l) {x : PadicAlgCl p} (hx : x ∈ F)
    (hx1 : ‖x‖ ≤ 1) (hxl : ‖x * l x‖ ≤ ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    x ^ k ∈ F ∧ ‖x ^ k‖ ≤ 1 ∧ ‖x ^ k * l (x ^ k)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, norm_one]
    exact ⟨F.one_mem, le_rfl, w057156 hl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ]
    refine ⟨F.mul_mem h1 hx, ?_, w030358 hl h1 hx h2 hx1 h3 hxl⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hx1

theorem w204022 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : w767388 p F l) {ζ : PadicAlgCl p} (w110550 : ζ ∈ F)
    (w396909 : ζ ≠ 0) (k : ℕ) : ‖l (ζ ^ k) - k * l ζ‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, sub_zero]
    exact w057156 hl
  | succ k ih =>
    have hE := hl.1 (ζ ^ k) (pow_mem w110550 k) ζ w110550 (pow_ne_zero k w396909) w396909
    have e : l (ζ ^ (k + 1)) - ((k + 1 : ℕ) : PadicAlgCl p) * l ζ =
        (l (ζ ^ k * ζ) - l (ζ ^ k) - l ζ) + (l (ζ ^ k) - k * l ζ) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (w550962 _ _).trans (max_le hE ih)

theorem w180477 {p : ℕ} [Fact p.Prime] {m : ℕ} (w527694 : ¬ p ∣ m) :
    ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) m, PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 w527694

theorem w703241 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : w767388 p F l) (b : ℚ_[p]) (hb : ‖b‖ ≤ 1) :
    ‖algebraMap ℚ_[p] (PadicAlgCl p) b * l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
  by_cases w055743 : b = 0
  · rw [w055743, map_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  set x : ℤ_[p] := ⟨b, hb⟩ with w099048
  have hx : x ≠ 0 := fun h => w055743 (congrArg Subtype.val h)
  have hs := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) (PadicInt.unitCoeff_spec hx)
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hs
  set u : ℚ_[p] := ((PadicInt.unitCoeff hx : ℤ_[p]) : ℚ_[p]) with w657862
  have hu : ‖u‖ = 1 := by
    rw [w657862, ← PadicInt.norm_def]
    exact PadicInt.norm_units _
  have hbx : b = u * (p : ℚ_[p]) ^ x.valuation := hs
  have w675870 : (p : PadicAlgCl p) ∈ F := F.natCast_mem p
  have hp1 : ‖(p : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p
  have w159769 : ‖l p‖ ≤ 1 := by
    have h := w550962 (l p - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hl.2.2.1.trans hp1) le_rfl)
  have w618899 : ‖(p : PadicAlgCl p) * l p‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) w159769
  obtain ⟨w887421, hP1, hPl⟩ := w355370 hl w675870 hp1 w618899 x.valuation
  have w721042 : ‖algebraMap ℚ_[p] (PadicAlgCl p) u‖ = 1 := by rw [PadicAlgCl.norm_extends, hu]
  have w723382 : ‖algebraMap ℚ_[p] (PadicAlgCl p) u * l (algebraMap ℚ_[p] (PadicAlgCl p) u)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul, w721042, one_mul]
    exact hl.2.2.2 u hu
  have e : algebraMap ℚ_[p] (PadicAlgCl p) b =
      algebraMap ℚ_[p] (PadicAlgCl p) u * (p : PadicAlgCl p) ^ x.valuation := by
    rw [hbx, map_mul, map_pow, map_natCast]
  rw [e]
  exact w030358 hl (F.algebraMap_mem u) w887421 w721042.le hP1 w723382 hPl

theorem w641015 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m) (w527694 : ¬ p ∣ m) (w124710 : ζ ^ m = 1) (w110550 : ζ ∈ F)
    (l : PadicAlgCl p → PadicAlgCl p) (hl : w767388 p F l) :
    ∀ r ∈ w682062 p ζ, ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  intro r hr
  have hr' : r ∈ Subring.closure
      (insert ζ (algebraMap ℚ_[p] (PadicAlgCl p) '' {b | ‖b‖ ≤ 1})) := hr
  have w396909 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at w124710
    exact zero_ne_one w124710
  have hζ1 : ‖ζ‖ = 1 := by
    have h := congrArg norm w124710
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  refine (Subring.closure_induction
    (p := fun x _ => x ∈ F ∧ ‖x‖ ≤ 1 ∧ ‖x * l x‖ ≤ ‖(p : PadicAlgCl p)‖)
    ?_ ?_ ?_ ?_ ?_ ?_ hr').2.2
  · intro x hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · subst x
      refine ⟨w110550, hζ1.le, ?_⟩
      have hk := w204022 hl w110550 w396909 m
      rw [w124710] at hk
      have h := w550962 (l 1) (-(l 1 - m * l ζ))
      rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel, norm_mul, w180477 w527694,
        one_mul] at h
      rw [norm_mul, hζ1, one_mul]
      exact h.trans (max_le (w057156 hl) hk)
    · have hb' : ‖b‖ ≤ 1 := hb
      refine ⟨F.algebraMap_mem b, ?_, w703241 hl b hb'⟩
      rw [PadicAlgCl.norm_extends]
      exact hb'
  · refine ⟨F.zero_mem, by rw [norm_zero]; exact zero_le_one, ?_⟩
    rw [zero_mul, norm_zero]
    exact norm_nonneg _
  · refine ⟨F.one_mem, norm_one.le, ?_⟩
    rw [one_mul]
    exact w057156 hl
  · rintro x y - - ⟨hxF, hx1, hxl⟩ ⟨w726112, hy1, w352298⟩
    refine ⟨F.add_mem hxF w726112, (w550962 _ _).trans (max_le hx1 hy1), ?_⟩
    have hE := hl.2.1 x hxF y w726112
    have e : (x + y) * l (x + y) =
        x * l x + y * l y + ((x + y) * l (x + y) - x * l x - y * l y) := by ring
    rw [e]
    exact w107655 _ _ _ hxl w352298
      (hE.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le hx1 hy1)))
  · rintro x - ⟨hxF, hx1, hxl⟩
    refine ⟨F.neg_mem hxF, by rw [norm_neg]; exact hx1, ?_⟩
    have hE := hl.2.1 x hxF (-x) (F.neg_mem hxF)
    rw [norm_neg] at hE
    have e : -x * l (-x) =
        -(x * l x) + -((x + -x) * l (x + -x) - x * l x - -x * l (-x)) := by ring
    rw [e]
    refine (w550962 _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]
      exact hxl
    · rw [norm_neg]
      exact hE.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le hx1 hx1))
  · rintro x y - - ⟨hxF, hx1, hxl⟩ ⟨w726112, hy1, w352298⟩
    refine ⟨F.mul_mem hxF w726112, ?_, w030358 hl hxF w726112 hx1 hy1 hxl w352298⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx1).trans hy1

theorem w402826 (p : ℕ) [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem w819988 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p

theorem w895403 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]))‖ = ‖(p : ℚ_[p])‖ :=
    PadicAlgCl.norm_extends (p := p) _
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem w313092 (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p)
    (hz : ‖z - 1‖ ≤ ‖(p : PadicAlgCl p)‖) : ‖z‖ = 1 := by
  have h3 : ‖z - 1‖ < 1 := hz.trans_lt (w895403 p)
  have h1 := w402826 p (z - 1) 1
  rw [sub_add_cancel, norm_one] at h1
  have h2 := w402826 p z (-(z - 1))
  rw [show z + -(z - 1) = 1 by ring, norm_one, norm_neg] at h2
  apply le_antisymm (h1.trans (max_le h3.le le_rfl))
  by_contra h4
  rw [not_le] at h4
  have := max_lt h4 h3
  linarith

theorem w540432 (p : ℕ) [Fact p.Prime] (a b d : PadicAlgCl p) (B : ℝ) (ha : ‖a‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ B) : ‖a + b + d‖ ≤ B :=
  (w402826 p _ _).trans (max_le ((w402826 p _ _).trans (max_le ha hb)) hd)

theorem w530788 (p : ℕ) [Fact p.Prime] (c X Y : PadicAlgCl p) (hc : ‖c‖ ≤ 1)
    (hX : ‖X‖ ≤ ‖(p : PadicAlgCl p)‖) (hY : ‖Y‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖c * X - Y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  rw [sub_eq_add_neg]
  refine (w402826 p _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hX
  · rw [norm_neg]; exact hY

theorem w679833 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m) (w124710 : ζ ^ m = 1) (hζ : ζ ∈ F)
    {r : PadicAlgCl p} (hr : r ∈ w682062 p ζ) : r ∈ F ∧ ‖r‖ ≤ 1 := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · rw [hx]
      refine ⟨hζ, ?_⟩
      have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, w124710, norm_one]
      exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h1)
    · exact ⟨F.algebraMap_mem b, (PadicAlgCl.norm_extends (p := p) b).le.trans hb⟩
  | zero => exact ⟨zero_mem F, by simp⟩
  | one => exact ⟨one_mem F, by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, (w402826 p x y).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hy.2

theorem w558282 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : w767388 p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (w452736 : π ≠ 0) (k : ℕ) : ‖l (π ^ k) - k * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    have h := hl.1 1 (one_mem F) 1 (one_mem F) one_ne_zero one_ne_zero
    have e1 : l (1 * 1) - l 1 - l 1 = -(l (π ^ 0) - ((0 : ℕ) : PadicAlgCl p) * l π) := by
      simp
    rw [e1, norm_neg] at h
    exact h
  | succ k ih =>
    have h := hl.1 (π ^ k) (pow_mem hπ k) π hπ (pow_ne_zero k w452736) w452736
    have e1 : l (π ^ (k + 1)) - ((k + 1 : ℕ) : PadicAlgCl p) * l π =
        (l (π ^ k * π) - l (π ^ k) - l π) + (l (π ^ k) - k * l π) := by
      rw [pow_succ]; push_cast; ring
    rw [e1]
    exact (w402826 p _ _).trans (max_le h ih)

theorem w690577 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : w767388 p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (w452736 : π ≠ 0) (w237831 : ‖π‖ ≤ 1) (r : PadicAlgCl p) (w461320 : r ∈ F) (hr1 : ‖r‖ ≤ 1)
    (w573582 : ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    ‖r * π ^ k * l (r * π ^ k) - k * r * π ^ k * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases hr0 : r = 0
  · subst hr0
    have e0 : (0 : PadicAlgCl p) * π ^ k * l (0 * π ^ k) - k * 0 * π ^ k * l π = 0 := by ring
    rw [e0, norm_zero]
    exact norm_nonneg _
  · have h1 := hl.1 r w461320 (π ^ k) (pow_mem hπ k) hr0 (pow_ne_zero k w452736)
    have h2 := w558282 p F l hl π hπ w452736 k
    have hpk : ‖π ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) w237831
    have w271661 : ‖r * π ^ k‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hpk
    have e1 : r * π ^ k * l (r * π ^ k) - k * r * π ^ k * l π = π ^ k * (r * l r) +
        r * π ^ k * ((l (r * π ^ k) - l r - l (π ^ k)) + (l (π ^ k) - k * l π)) := by ring
    rw [e1]
    refine (w402826 p _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hpk).trans w573582
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) w271661).trans
        ((w402826 p _ _).trans (max_le h1 h2))

theorem w126753 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : w767388 p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (w452736 : π ≠ 0) (w237831 : ‖π‖ ≤ 1) (a : ℕ → PadicAlgCl p)
    (ha : ∀ k, a k ∈ F ∧ ‖a k‖ ≤ 1 ∧ ‖a k * l (a k)‖ ≤ ‖(p : PadicAlgCl p)‖) (s : Finset ℕ) :
    (∑ k ∈ s, a k * π ^ k) ∈ F ∧ ‖∑ k ∈ s, a k * π ^ k‖ ≤ 1 ∧
      ‖(∑ k ∈ s, a k * π ^ k) * l (∑ k ∈ s, a k * π ^ k) -
        (∑ k ∈ s, (k : PadicAlgCl p) * a k * π ^ k) * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul, sub_self, norm_zero]
    exact ⟨zero_mem F, zero_le_one, norm_nonneg _⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    obtain ⟨w045178, hS1, hS⟩ := ih
    generalize (∑ k ∈ s, a k * π ^ k) = S at w045178 hS1 hS ⊢
    generalize (∑ k ∈ s, (k : PadicAlgCl p) * a k * π ^ k) = T at hS ⊢
    have htF : a j * π ^ j ∈ F := mul_mem (ha j).1 (pow_mem hπ j)
    have hpj : ‖π ^ j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) w237831
    have w038255 : ‖a j * π ^ j‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha j).2.1).trans hpj
    refine ⟨add_mem htF w045178, (w402826 p _ _).trans (max_le w038255 hS1), ?_⟩
    have h2 := hl.2.1 (a j * π ^ j) htF S w045178
    have h3 := w690577 p F l hl π hπ w452736 w237831 (a j) (ha j).1 (ha j).2.1 (ha j).2.2 j
    have e1 : (a j * π ^ j + S) * l (a j * π ^ j + S) -
        ((j : PadicAlgCl p) * a j * π ^ j + T) * l π =
        ((a j * π ^ j + S) * l (a j * π ^ j + S) - a j * π ^ j * l (a j * π ^ j) - S * l S) +
        (a j * π ^ j * l (a j * π ^ j) - j * a j * π ^ j * l π) + (S * l S - T * l π) := by
      ring
    rw [e1]
    refine w540432 p _ _ _ _ ?_ h3 hS
    exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le w038255 hS1))

theorem w875583 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (L : PadicAlgCl p → PadicAlgCl p) (hL : w767388 p F L) (π : PadicAlgCl p) (hπ : π ∈ F)
    (w452736 : π ≠ 0) (e : ℕ) (v : PadicAlgCl p) (w498977 : v ∈ F) (hv1 : ‖v‖ = 1)
    (w601777 : π ^ e = (p : PadicAlgCl p) * v) (T : PadicAlgCl p)
    (hP : ‖v * L v - T * L π‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖((e : PadicAlgCl p) - T / v) * L π - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have w961853 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv1; exact zero_ne_one hv1
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hA := w558282 p F L hL π hπ w452736 e
  rw [w601777] at hA
  have hB := hL.1 (p : PadicAlgCl p) (natCast_mem F p) v w498977 hpne w961853
  have hC := hL.2.2.1
  have w920957 : v⁻¹ * (v * L v) = L v := by rw [← mul_assoc, inv_mul_cancel₀ w961853, one_mul]
  have e1 : ((e : PadicAlgCl p) - T / v) * L π - 1 =
      (-(L ((p : PadicAlgCl p) * v) - e * L π) + (L ((p : PadicAlgCl p) * v) - L p - L v) +
        (L p - 1)) + v⁻¹ * (v * L v - T * L π) := by
    rw [div_eq_mul_inv]; linear_combination (-1 : PadicAlgCl p) * w920957
  rw [e1]
  have w731994 : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv1, inv_one]
  refine (w402826 p _ _).trans (max_le ?_ ?_)
  · refine w540432 p _ _ _ _ ?_ hB hC
    rw [norm_neg]; exact hA
  · rw [norm_mul, w731994, one_mul]; exact hP

theorem w998644 (p : ℕ) [Fact p.Prime] (γ a b : PadicAlgCl p)
    (ha : ‖γ * a - 1‖ ≤ ‖(p : PadicAlgCl p)‖) (hb : ‖γ * b - 1‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧ ‖c‖ ≤ 1 ∧ c * b = a := by
  have hb1 := w313092 p _ hb
  have w341837 : γ * b ≠ 0 := by intro h; rw [h, norm_zero] at hb1; exact zero_ne_one hb1
  have w055743 : b ≠ 0 := right_ne_zero_of_mul w341837
  have hc : ‖a / b - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    have e1 : a / b - 1 = ((γ * a - 1) + -(γ * b - 1)) / (γ * b) := by
      rw [eq_div_iff w341837, sub_mul, show a / b * (γ * b) = γ * (a / b * b) by ring,
        div_mul_cancel₀ a w055743]
      ring
    rw [e1, norm_div, hb1, div_one]
    refine (w402826 p _ _).trans (max_le ha ?_)
    rw [norm_neg]; exact hb
  refine ⟨a / b, hc, ?_, div_mul_cancel₀ a w055743⟩
  have h := w402826 p (a / b - 1) 1
  rw [sub_add_cancel, norm_one] at h
  exact h.trans (max_le (hc.trans (w819988 p)) le_rfl)

theorem w187873 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (l l' : PadicAlgCl p → PadicAlgCl p)
    (hl : w767388 p F l) (hl' : w767388 p F l')
    (hR : ∀ r ∈ w682062 p ζ, ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hR' : ∀ r ∈ w682062 p ζ, ‖r * l' r‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ‖c * l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨he, hm, -, w124710, w110550, w260178, hu, -, w601777, hu1, hrep, -, w107972⟩ := hF
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnπ : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, w601777, norm_mul, hu1, mul_one]
  have w452736 : π ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow he.ne'] at hnπ
    exact hpne (norm_eq_zero.mp hnπ.symm)
  have w237831 : ‖π‖ ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h2 := one_lt_pow₀ h he.ne'
    rw [hnπ] at h2
    linarith [w819988 p]
  have w073579 : ∀ r ∈ w682062 p ζ, r ∈ F ∧ ‖r‖ ≤ 1 := fun r hr => w679833 p F ζ m hm w124710 w110550 hr
  have w724196 : ∀ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ w682062 p ζ) →
      ∃ T : PadicAlgCl p, U.eval π ∈ F ∧ ‖U.eval π‖ ≤ 1 ∧
        ‖U.eval π * l (U.eval π) - T * l π‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
        ‖U.eval π * l' (U.eval π) - T * l' π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro U hU
    obtain ⟨h1, h2, h3⟩ := w126753 p F l hl π w260178 w452736 w237831 U.coeff
      (fun k => ⟨(w073579 _ (hU k)).1, (w073579 _ (hU k)).2, hR _ (hU k)⟩)
      (Finset.range (U.natDegree + 1))
    obtain ⟨-, -, h4⟩ := w126753 p F l' hl' π w260178 w452736 w237831 U.coeff
      (fun k => ⟨(w073579 _ (hU k)).1, (w073579 _ (hU k)).2, hR' _ (hU k)⟩)
      (Finset.range (U.natDegree + 1))
    rw [Polynomial.eval_eq_sum_range]
    exact ⟨_, h1, h2, h3, h4⟩
  obtain ⟨w514675, w498977, -, hPl, w005295⟩ := w724196 u hu
  obtain ⟨c, hc1, w621878, hcb⟩ := w998644 p _ _ _
    (w875583 p F l hl π w260178 w452736 e _ w498977 hu1 w601777 w514675 hPl)
    (w875583 p F l' hl' π w260178 w452736 e _ w498977 hu1 w601777 w514675 w005295)
  have w575570 : ∀ y ∈ F, ‖y‖ = 1 → ‖c * l' y - l y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro y w726112 hy1
    obtain ⟨U, hU, hyU⟩ := hrep y w726112 hy1.le
    obtain ⟨T, -, -, h1, h2⟩ := w724196 U hU
    rw [← hyU] at h1 h2
    have e1 : y * (c * l' y - l y) =
        c * (y * l' y - T * l' π) - (y * l y - T * l π) + T * (c * l' π - l π) := by ring
    rw [hcb, sub_self, mul_zero, add_zero] at e1
    have h3 : ‖y * (c * l' y - l y)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
      rw [e1]; exact w530788 p c _ _ w621878 h2 h1
    rwa [norm_mul, hy1, one_mul] at h3
  have w174114 : ∀ k : ℕ, ‖c * l' (π ^ k) - l (π ^ k)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro k
    have e1 : c * l' (π ^ k) - l (π ^ k) = (c * (l' (π ^ k) - k * l' π) - (l (π ^ k) - k * l π))
        + k * (c * l' π - l π) := by ring
    rw [e1, hcb, sub_self, mul_zero, add_zero]
    exact w530788 p c _ _ w621878 (w558282 p F l' hl' π w260178 w452736 k)
      (w558282 p F l hl π w260178 w452736 k)
  have w087707 : ∀ a ∈ F, ∀ b ∈ F, a ≠ 0 → b ≠ 0 →
      ‖(c * l' (a * b) - l (a * b)) - (c * l' a - l a) - (c * l' b - l b)‖ ≤
        ‖(p : PadicAlgCl p)‖ := by
    intro a ha b hb ha0 w055743
    have e1 : (c * l' (a * b) - l (a * b)) - (c * l' a - l a) - (c * l' b - l b) =
        c * (l' (a * b) - l' a - l' b) - (l (a * b) - l a - l b) := by ring
    rw [e1]
    exact w530788 p c _ _ w621878 (hl'.1 a ha b hb ha0 w055743) (hl.1 a ha b hb ha0 w055743)
  refine ⟨c, hc1, fun x hxF hx0 => ?_⟩
  obtain ⟨n, hn⟩ := w107972 x hxF hx0
  have w725594 : ‖π‖ ≠ 0 := norm_ne_zero_iff.mpr w452736
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at hn
    have w813202 : π ^ k ≠ 0 := pow_ne_zero k w452736
    have w726112 : x / π ^ k ∈ F := div_mem hxF (pow_mem w260178 k)
    have hy1 : ‖x / π ^ k‖ = 1 := by
      rw [norm_div, norm_pow, hn, div_self (pow_ne_zero k w725594)]
    have hy0 : x / π ^ k ≠ 0 := div_ne_zero hx0 w813202
    have h1 := w087707 _ w726112 _ (pow_mem w260178 k) hy0 w813202
    rw [div_mul_cancel₀ x w813202] at h1
    have e1 : c * l' x - l x = ((c * l' x - l x) - (c * l' (x / π ^ k) - l (x / π ^ k)) -
        (c * l' (π ^ k) - l (π ^ k))) + (c * l' (x / π ^ k) - l (x / π ^ k)) +
        (c * l' (π ^ k) - l (π ^ k)) := by ring
    rw [e1]
    exact w540432 p _ _ _ _ h1 (w575570 _ w726112 hy1) (w174114 k)
  · rw [zpow_neg, zpow_natCast] at hn
    have w813202 : π ^ k ≠ 0 := pow_ne_zero k w452736
    have w726112 : x * π ^ k ∈ F := mul_mem hxF (pow_mem w260178 k)
    have hy1 : ‖x * π ^ k‖ = 1 := by
      rw [norm_mul, norm_pow, hn, inv_mul_cancel₀ (pow_ne_zero k w725594)]
    have h1 := w087707 x hxF _ (pow_mem w260178 k) hx0 w813202
    have e1 : c * l' x - l x = (c * l' (x * π ^ k) - l (x * π ^ k)) +
        -(c * l' (π ^ k) - l (π ^ k)) + -((c * l' (x * π ^ k) - l (x * π ^ k)) -
        (c * l' x - l x) - (c * l' (π ^ k) - l (π ^ k))) := by ring
    rw [e1]
    refine w540432 p _ _ _ _ (w575570 _ w726112 hy1) ?_ ?_
    · rw [norm_neg]; exact w174114 k
    · rw [norm_neg]; exact h1

theorem w952183 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem w647902 {p : ℕ} [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p

theorem w645025 {p : ℕ} [Fact p.Prime] {F F' : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (h : F ≤ F') {l : PadicAlgCl p → PadicAlgCl p} (hl : w767388 p F' l) : w767388 p F l :=
  ⟨fun a ha b hb => hl.1 a (h ha) b (h hb), fun a ha b hb => hl.2.1 a (h ha) b (h hb),
    hl.2.2.1, hl.2.2.2⟩

theorem w146490 {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : w767388 p F l) {c : PadicAlgCl p}
    (hc : ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖) : w767388 p F (fun x => c * l x) := by
  have hc1 : ‖c‖ ≤ 1 := by
    have h := w952183 (c - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hc.trans w647902) le_rfl)
  obtain ⟨h1, h2, h3, h4⟩ := hl
  refine ⟨fun a ha b hb ha0 w055743 => ?_, fun a ha b hb => ?_, ?_, fun b hb => ?_⟩
  · have e1 : c * l (a * b) - c * l a - c * l b = c * (l (a * b) - l a - l b) := by ring
    show ‖c * l (a * b) - c * l a - c * l b‖ ≤ _
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h1 a ha b hb ha0 w055743)
  · have e1 : (a + b) * (c * l (a + b)) - a * (c * l a) - b * (c * l b) =
        c * ((a + b) * l (a + b) - a * l a - b * l b) := by ring
    show ‖(a + b) * (c * l (a + b)) - a * (c * l a) - b * (c * l b)‖ ≤ _
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h2 a ha b hb)
  · have e1 : c * l p - 1 = c * (l p - 1) + (c - 1) := by ring
    show ‖c * l p - 1‖ ≤ _
    rw [e1]
    refine (w952183 _ _).trans (max_le ?_ hc)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans h3
  · show ‖c * l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h4 b hb)

theorem w522354 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p)), Frame p F e m ζ π u := by
  obtain ⟨π, hπ, e, he, w601777, w107972⟩ := w529599 p F
  obtain ⟨ζ, hζ, m, hm, w527694, w124710, hres, w666257⟩ := w415507 p F
  obtain ⟨u, hu⟩ := w377529 p F π hπ e he w601777 w107972 ζ hζ m hm w527694 w124710 hres w666257
  exact ⟨e, m, ζ, π, u, hu⟩

theorem w369441 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : ∃ l : PadicAlgCl p → PadicAlgCl p, w767388 p F l := by
  obtain ⟨e, m, ζ, π, u, hF⟩ := w522354 p F
  exact w773345 p F e m ζ π u hF
    (fun G H n hG hH w875819 w691000 hGH => w992887 p F e m ζ π u hF G H n hG hH w875819 w691000 hGH)

theorem w199536 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] {l l' : PadicAlgCl p → PadicAlgCl p}
    (hl : w767388 p F l) (hl' : w767388 p F l') :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ‖c * l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨e, m, ζ, π, u, hF⟩ := w522354 p F
  have hF' := hF
  unfold Frame at hF'
  obtain ⟨-, hm, w527694, w124710, w110550, -⟩ := hF'
  exact w187873 p F e m ζ π u hF l l' hl hl' (w641015 p F ζ m hm w527694 w124710 w110550 l hl)
    (w641015 p F ζ m hm w527694 w124710 w110550 l' hl')

theorem v760076 (p : ℕ) [Fact p.Prime] : ∃ l : PadicAlgCl p → PadicAlgCl p,
    (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
    (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
    ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨Fs, hmono, hfin, hcov⟩ := w163029 p
  have step : ∀ (n : ℕ) (l : PadicAlgCl p → PadicAlgCl p), w767388 p (Fs n) l →
      ∃ l' : PadicAlgCl p → PadicAlgCl p, w767388 p (Fs (n + 1)) l' ∧
        ∀ x ∈ Fs n, x ≠ 0 → ‖l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro n l hl
    have := hfin n
    have := hfin (n + 1)
    obtain ⟨w702372, w308160⟩ := w369441 p (Fs (n + 1))
    obtain ⟨c, hc, w005232⟩ := w199536 p (Fs n) hl (w645025 (hmono (Nat.le_succ n)) w308160)
    exact ⟨fun x => c * w702372 x, w146490 w308160 hc, w005232⟩
  choose w319538 w435384 using step
  have h0 : ∃ l : PadicAlgCl p → PadicAlgCl p, w767388 p (Fs 0) l := by
    have := hfin 0
    exact w369441 p (Fs 0)
  let sq : (n : ℕ) → {l : PadicAlgCl p → PadicAlgCl p // w767388 p (Fs n) l} := fun n =>
    Nat.rec (motive := fun n => {l : PadicAlgCl p → PadicAlgCl p // w767388 p (Fs n) l})
      ⟨h0.choose, h0.choose_spec⟩ (fun n s => ⟨w319538 n s.1 s.2, (w435384 n s.1 s.2).1⟩) n
  have hsucc : ∀ n, (sq (n + 1)).1 = w319538 n (sq n).1 (sq n).2 := fun n => rfl
  have w337904 : ∀ m n, m ≤ n → ∀ x ∈ Fs m, x ≠ 0 →
      ‖(sq n).1 x - (sq m).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      intro x _ _
      rw [sub_self, norm_zero]
      exact norm_nonneg _
    | succ n hmn ih =>
      intro x hx hx0
      have h1 := (w435384 n (sq n).1 (sq n).2).2 x (hmono hmn hx) hx0
      rw [← hsucc] at h1
      have e1 : (sq (n + 1)).1 x - (sq m).1 x =
          ((sq (n + 1)).1 x - (sq n).1 x) + ((sq n).1 x - (sq m).1 x) := by ring
      rw [e1]
      exact (w952183 _ _).trans (max_le h1 (ih x hx hx0))
  let N : PadicAlgCl p → ℕ := fun x => Nat.find (hcov x)
  have hN : ∀ x, x ∈ Fs (N x) := fun x => Nat.find_spec (hcov x)
  have w729679 : ∀ n x, x ∈ Fs n → N x ≤ n := fun n x hx => Nat.find_min' (hcov x) hx
  let L : PadicAlgCl p → PadicAlgCl p := fun x => (sq (N x)).1 x
  have key : ∀ n x, x ∈ Fs n → x ≠ 0 → ‖L x - (sq n).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro n x hx hx0
    rw [norm_sub_rev]
    exact w337904 (N x) n (w729679 n x hx) x (hN x) hx0
  have w362322 : ∀ n x, x ∈ Fs n →
      ‖x * L x - x * (sq n).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x‖ := by
    intro n x hx
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · rw [← mul_sub, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (key n x hx hx0) (norm_nonneg _)
  have w660186 : ∀ x n, N x ≤ n → x ∈ Fs n := fun x n h => hmono h (hN x)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a b ha hb
    let n := max (max (N a) (N b)) (N (a * b))
    have han : a ∈ Fs n := w660186 a n (le_trans (le_max_left _ _) (le_max_left _ _))
    have w872332 : b ∈ Fs n := w660186 b n (le_trans (le_max_right _ _) (le_max_left _ _))
    have w905294 : a * b ∈ Fs n := w660186 (a * b) n (le_max_right _ _)
    have e1 : L (a * b) - L a - L b = ((L (a * b) - (sq n).1 (a * b)) +
        ((sq n).1 (a * b) - (sq n).1 a - (sq n).1 b)) + ((sq n).1 a - L a) +
        ((sq n).1 b - L b) := by ring
    rw [e1]
    refine (w952183 _ _).trans (max_le ((w952183 _ _).trans (max_le ((w952183 _ _).trans
      (max_le (key n _ w905294 (mul_ne_zero ha hb)) ((sq n).2.1 a han b w872332 ha hb))) ?_)) ?_)
    · rw [norm_sub_rev]; exact key n a han ha
    · rw [norm_sub_rev]; exact key n b w872332 hb
  · intro a b
    let n := max (max (N a) (N b)) (N (a + b))
    have han : a ∈ Fs n := w660186 a n (le_trans (le_max_left _ _) (le_max_left _ _))
    have w872332 : b ∈ Fs n := w660186 b n (le_trans (le_max_right _ _) (le_max_left _ _))
    have w905294 : a + b ∈ Fs n := w660186 (a + b) n (le_max_right _ _)
    have hP := norm_nonneg (p : PadicAlgCl p)
    have e1 : (a + b) * L (a + b) - a * L a - b * L b =
        (((a + b) * L (a + b) - (a + b) * (sq n).1 (a + b)) +
        ((a + b) * (sq n).1 (a + b) - a * (sq n).1 a - b * (sq n).1 b)) +
        (a * (sq n).1 a - a * L a) + (b * (sq n).1 b - b * L b) := by ring
    rw [e1]
    have t1 : ‖(a + b) * L (a + b) - (a + b) * (sq n).1 (a + b)‖ ≤
        ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ :=
      (w362322 n (a + b) w905294).trans (mul_le_mul_of_nonneg_left (w952183 a b) hP)
    have w823203 : ‖a * (sq n).1 a - a * L a‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
      rw [norm_sub_rev]
      exact (w362322 n a han).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hP)
    have w748634 : ‖b * (sq n).1 b - b * L b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
      rw [norm_sub_rev]
      exact (w362322 n b w872332).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hP)
    exact (w952183 _ _).trans (max_le ((w952183 _ _).trans (max_le ((w952183 _ _).trans
      (max_le t1 ((sq n).2.2.1 a han b w872332))) w823203)) w748634)
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp1 : (p : PadicAlgCl p) ∈ Fs 0 := natCast_mem (Fs 0) p
    have e1 : L p - 1 = (L p - (sq 0).1 p) + ((sq 0).1 p - 1) := by ring
    rw [e1]
    exact (w952183 _ _).trans (max_le (key 0 _ hp1 hp0) (sq 0).2.2.2.1)

end w236493

theorem w236493 : w553869 := by
  intro p _
  exact w236493.v760076 p

end w439130.w469703
