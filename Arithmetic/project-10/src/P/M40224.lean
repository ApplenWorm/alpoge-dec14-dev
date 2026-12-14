module
public import P.M91306

@[expose] public section

namespace w387988

open PeriodPair MeasureTheory Set Filter Topology

private noncomputable def w565799 (L : PeriodPair) : PeriodPair where
  ω₁ := starRingEnd ℂ L.ω₁
  ω₂ := starRingEnd ℂ L.ω₂
  indep := LinearIndependent.pair_iff.2 fun s t h => LinearIndependent.pair_iff.1 L.indep s t (by
    simpa [Complex.real_smul] using congrArg (starRingEnd ℂ) h)

private lemma w409465 {L : PeriodPair} {z : ℂ} :
    z ∈ (w565799 L).lattice ↔ starRingEnd ℂ z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, w565799]
  exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, by simp [← h]⟩,
    fun ⟨m, n, h⟩ => ⟨m, n, by rw [← Complex.conj_conj z, ← h]; simp⟩⟩

private lemma w694031 (L : PeriodPair) (n : ℕ) :
    (w565799 L).G n = starRingEnd ℂ (L.G n) := by
  let e : L.lattice ≃ (w565799 L).lattice :=
    ⟨fun l => ⟨starRingEnd ℂ l, w409465.2 (by simp)⟩,
      fun l => ⟨starRingEnd ℂ l, w409465.1 l.2⟩, fun l => by simp, fun l => by simp⟩
  rw [PeriodPair.G, PeriodPair.G, Complex.conj_tsum, ← e.tsum_eq]
  simp [e]

private lemma w680610 (hrec : w390926) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) :
    ∀ n, 3 ≤ n → starRingEnd ℂ (L.G n) = L.G n := by
  have h4 : starRingEnd ℂ (L.G 4) = L.G 4 := by
    have h : starRingEnd ℂ (60 * L.G 4) = 60 * L.G 4 := h₂
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num) h
  have w911673 : starRingEnd ℂ (L.G 6) = L.G 6 := by
    have h : starRingEnd ℂ (140 * L.G 6) = 140 * L.G 6 := h₃
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num) h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
  · obtain rfl : n = 2 * k := by omega
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | w963490
    · exact h4
    · exact w911673
    have key : starRingEnd ℂ (((2 * k + 1) * (k - 3) : ℂ) * ((2 * k - 1) * L.G (2 * k))) =
        ((2 * k + 1) * (k - 3) : ℂ) * ((2 * k - 1) * L.G (2 * k)) := by
      rw [hrec L k w963490, map_mul, map_sum, map_ofNat]
      refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      simp [map_ofNat, ih (2 * m) (by omega) (by omega), ih (2 * (k - m)) (by omega) (by omega)]
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one] at key
    have hk : (k : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : k ≠ 3))
    have w578897 : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have w053627 : (2 * k - 1 : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : 2 * k ≠ 1))
    exact mul_left_cancel₀ w053627 (mul_left_cancel₀ (mul_ne_zero w578897 hk) key)
  · rw [L.G_eq_zero_of_odd n ho, map_zero]

private lemma w083892 (hrec : w390926) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) :
    (fun z => L.weierstrassPExcept 0 z - (w565799 L).weierstrassPExcept 0 z) =ᶠ[𝓝 0]
      0 := by
  have h2 := (w565799 L).hasFPowerSeriesAt_weierstrassPExcept 0
  have w639332 : (fun i : ℕ => if i = 0 then (w565799 L).weierstrassPExcept 0 0 else
      (i + 1) * (w565799 L).sumInvPow 0 (i + 2)) =
      fun i : ℕ => if i = 0 then L.weierstrassPExcept 0 0 else (i + 1) * L.sumInvPow 0 (i + 2) := by
    funext i
    split_ifs with hi
    · simp
    · rw [PeriodPair.sumInvPow_zero, PeriodPair.sumInvPow_zero, w694031,
        w680610 hrec L h₂ h₃ _ (by omega)]
  rw [w639332] at h2
  have h3 := (L.hasFPowerSeriesAt_weierstrassPExcept 0).sub h2
  rw [sub_self] at h3
  filter_upwards [h3.eventually_eq_zero] with z hz
  simpa using hz

private lemma w023015 (hrec : w390926) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {z : ℂ}
    (hz : z ∉ L.lattice) (hz' : z ∉ (w565799 L).lattice) :
    L.weierstrassP z = (w565799 L).weierstrassP z := by
  set L' := w565799 L
  have hc (M : PeriodPair) : (M.lattice : Set ℂ).Countable := Set.countable_coe_iff.1
    (Countable.of_equiv (ℤ × ℤ) M.latticeEquivProd.toEquiv.symm)
  have hS := ((hc L).union (hc L')).mono (sdiff_subset (t := {0}))
  have hU := (hS.isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun z => L.weierstrassPExcept 0 z - L'.weierstrassPExcept 0 z)
      (((L.lattice : Set ℂ) ∪ L'.lattice) \ {0})ᶜ := fun w hw =>
    (L.analyticOnNhd_weierstrassPExcept 0 w fun h => hw ⟨Or.inl h.1, h.2⟩).sub
      (L'.analyticOnNhd_weierstrassPExcept 0 w fun h => hw ⟨Or.inr h.1, h.2⟩)
  have w333658 := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (fun h => h.2 rfl)
    (w083892 hrec L h₂ h₃) (fun h => h.1.elim hz hz')
  have e1 := L.weierstrassPExcept_add 0 z
  have e2 := L'.weierstrassPExcept_add 0 z
  simp only [ZeroMemClass.coe_zero] at e1 e2
  rw [← e1, ← e2, sub_eq_zero.1 w333658]

private lemma w279823 (hrec : w390926) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {l : ℂ}
    (hl : l ∈ (w565799 L).lattice) : l ∈ L.lattice := by
  by_contra w717807
  set L' := w565799 L
  have hnhds : ((L'.lattice : Set ℂ) \ {l} ∪ L.lattice)ᶜ ∈ 𝓝 l :=
    ((L'.isClosed_of_subset_lattice sdiff_subset).union L.isClosed_lattice).isOpen_compl.mem_nhds
      fun h => h.elim (fun h => h.2 rfl) w717807
  have heq : L'.weierstrassP =ᶠ[𝓝[≠] l] L.weierstrassP := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz w147078
    exact (w023015 hrec L h₂ h₃ (fun h => hz (Or.inr h))
      (fun h => hz (Or.inl ⟨h, w147078⟩))).symm
  have hnn := (L.analyticOnNhd_weierstrassP l w717807).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr heq, L'.order_weierstrassP l hl] at hnn
  exact absurd hnn (by decide)

private lemma w104617 (hrec : w390926) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {z : ℂ}
    (hz : z ∈ L.lattice) : starRingEnd ℂ z ∈ L.lattice :=
  w279823 hrec L h₂ h₃ (by rw [w409465, Complex.conj_conj]; exact hz)

private def w002733 (L : PeriodPair) (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) :
    L.lattice ≃ L.lattice where
  toFun l := ⟨starRingEnd ℂ l, hL l l.2⟩
  invFun l := ⟨starRingEnd ℂ l, hL l l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

private lemma w383217 (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.weierstrassP z) := by
  rw [weierstrassP, weierstrassP, Complex.conj_tsum, ← (w002733 L hL).tsum_eq]
  exact tsum_congr fun l => by simp [w002733]

private lemma w251496 (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.derivWeierstrassP z) := by
  rw [derivWeierstrassP, derivWeierstrassP, map_neg, Complex.conj_tsum,
    ← (w002733 L hL).tsum_eq]
  exact congrArg _ (tsum_congr fun l => by simp [w002733, map_ofNat])

private lemma w914667 (L : PeriodPair) {h : ℂ} (h2 : 2 * h ∈ L.lattice) :
    L.derivWeierstrassP h = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
  rw [show h - ((⟨2 * h, h2⟩ : L.lattice) : ℂ) = -h by simp; ring,
    L.derivWeierstrassP_neg] at h1
  linear_combination -h1 / 2

private lemma w232424 {g₂ g₃ x y : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hxy : x ≠ y) : 4 * (x ^ 2 + x * y + y ^ 2) = g₂ := by
  have h : (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - g₂) = 0 := by linear_combination hx - hy
  linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hxy)

private lemma w339973 {g₂ g₃ x y z : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hz : 4 * z ^ 3 - g₂ * z - g₃ = 0) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : x + y + z = 0 := by
  have h : (y - z) * (x + y + z) = 0 := by
    linear_combination (w232424 hx hy hxy - w232424 hx hz hxz) / 4
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hyz)

private lemma w356278 {g₂ g₃ x y z : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hz : 4 * z ^ 3 - g₂ * z - g₃ = 0) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : 12 * x ^ 2 - g₂ ≠ 0 ∧ g₂ - 3 * x ^ 2 ≠ 0 := by
  have h1 := w232424 hx hy hxy
  have hs := w339973 hx hy hz hxy hxz hyz
  constructor
  · rw [show 12 * x ^ 2 - g₂ = 4 * (x - y) * (x - z) by linear_combination h1 + 4 * (x - y) * hs]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 hxy)) (sub_ne_zero.2 hxz)
  · rw [show g₂ - 3 * x ^ 2 = (y - z) ^ 2 by linear_combination -h1 + (x + 3 * y - z) * hs]
    exact pow_ne_zero 2 (sub_ne_zero.2 hyz)

private lemma w023924 (L : PeriodPair) {α β : ℚ} {z : ℂ} (hz : z = α * L.ω₁ + β * L.ω₂)
    (h : ¬ (α.den = 1 ∧ β.den = 1)) : z ∉ L.lattice :=
  hz ▸ mul_ω₁_add_mul_ω₂_mem_lattice.not.mpr h

private lemma w804926 (L : PeriodPair) {h : ℂ} (hh : h ∉ L.lattice)
    (hd : L.derivWeierstrassP h = 0) :
    4 * L.weierstrassP h ^ 3 - L.g₂ * L.weierstrassP h - L.g₃ = 0 := by
  linear_combination -L.derivWeierstrassP_sq h hh + L.derivWeierstrassP h * hd

private lemma w110617 (hF : w513139) (L : PeriodPair) {x : ℂ}
    (hx : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0) :
    ∃ h : ℂ, h ∉ L.lattice ∧ 2 * h ∈ L.lattice ∧ L.weierstrassP h = x ∧
      ∃ y z : ℂ, 4 * y ^ 3 - L.g₂ * y - L.g₃ = 0 ∧ 4 * z ^ 3 - L.g₂ * z - L.g₃ = 0 ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have n₁ : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have n₂ : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have n₃ : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice :=
    w023924 L (α := 1 / 2) (β := 1 / 2) (by push_cast; ring) (by norm_num)
  have w781714 : ∀ w ∈ L.lattice, 2 * (w / 2) ∈ L.lattice := fun w hw => by
    rwa [mul_div_cancel₀ _ two_ne_zero]
  have m₁ := w781714 _ L.ω₁_mem_lattice
  have m₂ := w781714 _ L.ω₂_mem_lattice
  have m₃ := w781714 _ (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
  have ne : ∀ {z w : ℂ}, z ∉ L.lattice → w ∉ L.lattice → z - w ∉ L.lattice →
      z + w ∉ L.lattice → L.weierstrassP z ≠ L.weierstrassP w :=
    fun hz hw h1 h2 h => ((hF L).2 _ hz _ hw h).elim h1 h2
  have d₁₂ := ne n₁ n₂ (w023924 L (α := 1 / 2) (β := -1 / 2) (by push_cast; ring)
    (by norm_num)) (w023924 L (α := 1 / 2) (β := 1 / 2) (by push_cast; ring) (by norm_num))
  have w026626 := ne n₁ n₃ (w023924 L (α := 0) (β := -1 / 2) (by push_cast; ring)
    (by norm_num)) (w023924 L (α := 1) (β := 1 / 2) (by push_cast; ring) (by norm_num))
  have d₂₃ := ne n₂ n₃ (w023924 L (α := -1 / 2) (β := 0) (by push_cast; ring)
    (by norm_num)) (w023924 L (α := 1 / 2) (β := 1) (by push_cast; ring) (by norm_num))
  have r₁ := w804926 L n₁ (w914667 L m₁)
  have r₂ := w804926 L n₂ (w914667 L m₂)
  have r₃ := w804926 L n₃ (w914667 L m₃)
  by_cases hx₁ : x = L.weierstrassP (L.ω₁ / 2)
  · exact ⟨_, n₁, m₁, hx₁.symm, _, _, r₂, r₃, hx₁ ▸ d₁₂, hx₁ ▸ w026626, d₂₃⟩
  by_cases hx₂ : x = L.weierstrassP (L.ω₂ / 2)
  · exact ⟨_, n₂, m₂, hx₂.symm, _, _, r₁, r₃, hx₂ ▸ d₁₂.symm, hx₂ ▸ d₂₃, w026626⟩
  have hx₃ : x = L.weierstrassP ((L.ω₁ + L.ω₂) / 2) := by
    by_contra hx₃
    have h' := w339973 hx r₂ r₃ hx₂ hx₃ d₂₃
    exact hx₁ (by linear_combination h' - w339973 r₁ r₂ r₃ d₁₂ w026626 d₂₃)
  exact ⟨_, n₃, m₃, hx₃.symm, _, _, r₁, r₂, hx₃ ▸ w026626.symm, hx₃ ▸ d₂₃.symm, d₁₂⟩

private lemma w052536 (hF : w513139) (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) (h : L.derivWeierstrassP z = 0) : 2 * z ∈ L.lattice := by
  obtain ⟨w, hw, w503105, hwz, -⟩ := w110617 hF L (w804926 L hz h)
  rcases (hF L).2 z hz w hw hwz.symm with h1 | h1
  · convert add_mem (add_mem h1 h1) w503105 using 1; ring
  · convert sub_mem (add_mem h1 h1) w503105 using 1; ring

private lemma w816754 (hF : w513139) (L : PeriodPair) {h : ℂ}
    (hh : h ∉ L.lattice) (h2 : 2 * h ∈ L.lattice) :
    12 * L.weierstrassP h ^ 2 - L.g₂ ≠ 0 ∧ L.g₂ - 3 * L.weierstrassP h ^ 2 ≠ 0 := by
  have hr := w804926 L hh (w914667 L h2)
  obtain ⟨-, -, -, -, y, z, hy, hz, hxy, hxz, hyz⟩ := w110617 hF L hr
  exact w356278 hr hy hz hxy hxz hyz

private lemma w427914 {P f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ t ∈ Ioc 0 a, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo 0 a, f' t ≠ 0)
    (w143643 : ContinuousOn f' (Ioo 0 a)) (hsq : ∀ t ∈ Ioo 0 a, f' t ^ 2 = P (f t))
    (hlim : Tendsto f (𝓝[>] 0) atTop) :
    (∀ x ∈ Ioi (f a), 0 < P x) ∧ IntegrableOn (fun x => (√(P x))⁻¹) (Ioi (f a)) ∧
      ∫ x in Ioi (f a), (√(P x))⁻¹ = a := by
  have hcont : ContinuousOn f (Ioc 0 a) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hsub : Ioo 0 a ⊆ Ioc 0 a := Ioo_subset_Ioc_self
  have hneg : ∀ t ∈ Ioo 0 a, f' t < 0 := by
    by_contra! hcon
    obtain ⟨t₀, ht₀, w539654⟩ := hcon
    have hpos : ∀ t ∈ Ioo 0 a, 0 < f' t := fun t ht => by
      by_contra! hle
      obtain ⟨s, hs, hs0⟩ := isPreconnected_Ioo.intermediate_value ht ht₀ w143643 ⟨hle, w539654⟩
      exact hf' s hs hs0
    have hmono : StrictMonoOn f (Ioc 0 a) :=
      strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ioc 0 a) hcont
        (fun t ht => (hf t (hsub (by simpa using ht))).hasDerivWithinAt)
        (fun t ht => hpos t (by simpa using ht))
    obtain ⟨t, w038255, w342257⟩ :=
      ((hlim.eventually_gt_atTop (f (a / 2))).and (Ioo_mem_nhdsGT (half_pos ha))).exists
    have : f t < f (a / 2) := hmono ⟨w342257.1, by linarith [w342257.2]⟩ ⟨half_pos ha, by linarith⟩ w342257.2
    linarith
  have hanti : StrictAntiOn f (Ioc 0 a) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ioc 0 a) hcont
      (fun t ht => (hf t (hsub (by simpa using ht))).hasDerivWithinAt)
      (fun t ht => hneg t (by simpa using ht))
  have w645884 : a ∈ Ioc 0 a := ⟨ha, le_rfl⟩
  have himage : f '' Ioo 0 a = Ioi (f a) := by
    ext x
    refine ⟨fun ⟨t, ht, hx⟩ => hx ▸ hanti (hsub ht) w645884 ht.2, fun hx => ?_⟩
    obtain ⟨s, hs1, w344415⟩ := ((hlim.eventually_gt_atTop x).and (Ioo_mem_nhdsGT ha)).exists
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' w344415.2.le
      (hcont.mono fun t ht => ⟨lt_of_lt_of_le w344415.1 ht.1, ht.2⟩) ⟨le_of_lt hx, hs1.le⟩
    exact ⟨t, ⟨lt_of_lt_of_le w344415.1 ht.1,
      lt_of_le_of_ne ht.2 fun h => by subst h; exact (ne_of_gt hx) htx.symm⟩, htx⟩
  have hderiv : ∀ t ∈ Ioo 0 a, HasDerivWithinAt f (f' t) (Ioo 0 a) t :=
    fun t ht => (hf t (hsub ht)).hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 a) := (hanti.mono hsub).injOn
  have w313712 : EqOn (fun t => |f' t| • (√(P (f t)))⁻¹) (fun _ => (1 : ℝ)) (Ioo 0 a) := by
    intro t ht
    dsimp only
    rw [smul_eq_mul, ← hsq t ht, Real.sqrt_sq_eq_abs, mul_inv_cancel₀ (abs_ne_zero.2 (hf' t ht))]
  refine ⟨?_, ?_, ?_⟩
  · rw [← himage]
    rintro x ⟨t, ht, rfl⟩
    rw [← hsq t ht]
    have := hf' t ht
    positivity
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact (integrableOn_const (by simp) (by simp)).congr_fun w313712.symm measurableSet_Ioo
  · rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioo w313712]
    simp [ha.le]

private lemma w742281 {a b c : ℝ} (hcb : c < b) (hba : b < a) :
    (fun x => c + (a - c) * (b - c) * (x - c)⁻¹) '' Ioi a = Ioo c b := by
  have hk : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : a < x := hx
    have h1 : 0 < x - c := by linarith
    have h2 := mul_pos hk (inv_pos.2 h1)
    have h3 : (a - c) * (b - c) * (x - c)⁻¹ < b - c := by
      rw [← div_eq_mul_inv, div_lt_iff₀ h1]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y - c := by linarith
    refine ⟨c + (a - c) * (b - c) * (y - c)⁻¹, ?_, ?_⟩
    · have h3 : a - c < (a - c) * (b - c) * (y - c)⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hy]
        nlinarith
      exact mem_Ioi.2 (by linarith)
    · have hy' : y - c ≠ 0 := hy.ne'
      have hk' : (a - c) * (b - c) ≠ 0 := hk.ne'
      simp only [add_sub_cancel_left]
      rw [mul_inv ((a - c) * (b - c)), inv_inv, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
      ring

private lemma w393668 {a b c : ℝ} (hcb : c < b) (hba : b < a)
    (hi : IntegrableOn (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioi a)) :
    IntegrableOn (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioo c b) ∧
      ∫ x in Ioo c b, (√(4 * (x - a) * (x - b) * (x - c)))⁻¹ =
        ∫ x in Ioi a, (√(4 * (x - a) * (x - b) * (x - c)))⁻¹ := by
  have hk : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
  have hderiv : ∀ x ∈ Ioi a, HasDerivWithinAt (fun x => c + (a - c) * (b - c) * (x - c)⁻¹)
      ((a - c) * (b - c) * (-1 / (x - c) ^ 2)) (Ioi a) x := by
    intro x hx
    have hx0 : x - c ≠ 0 := by have : a < x := hx; linarith
    have := ((((hasDerivAt_id x).sub_const c).inv hx0).const_mul ((a - c) * (b - c))).const_add c
    simpa using this.hasDerivWithinAt
  have hinj : InjOn (fun x => c + (a - c) * (b - c) * (x - c)⁻¹) (Ioi a) := by
    intro x hx y hy hxy
    have := inv_injective (mul_left_cancel₀ hk.ne' (add_left_cancel hxy))
    linarith
  have w167635 : EqOn (fun x => |(a - c) * (b - c) * (-1 / (x - c) ^ 2)| •
      (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (c + (a - c) * (b - c) * (x - c)⁻¹))
      (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioi a) := by
    intro x hx
    have hx0 : 0 < x - c := by have : a < x := hx; linarith
    have h1 : 4 * (c + (a - c) * (b - c) * (x - c)⁻¹ - a) *
        (c + (a - c) * (b - c) * (x - c)⁻¹ - b) * (c + (a - c) * (b - c) * (x - c)⁻¹ - c) =
        ((a - c) * (b - c) / (x - c) ^ 2) ^ 2 * (4 * (x - a) * (x - b) * (x - c)) := by
      field_simp
      ring
    have h2 : |(a - c) * (b - c) * (-1 / (x - c) ^ 2)| = (a - c) * (b - c) / (x - c) ^ 2 := by
      rw [abs_mul, abs_of_pos hk, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      ring
    have h4 : 0 < (a - c) * (b - c) / (x - c) ^ 2 := by positivity
    simp only [smul_eq_mul]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h4.le, h2, mul_inv,
      mul_inv_cancel_left₀ h4.ne']
  constructor
  · rw [← w742281 hcb hba,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact hi.congr_fun w167635.symm measurableSet_Ioi
  · rw [← w742281 hcb hba,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioi w167635

theorem w862121 : w050769 := by
  intro hF hrec W L Ω hL w976298
  set g₂ : ℝ := W.c₄ / 12 with w165619
  set g₃ : ℝ := W.c₆ / 216 with w750135
  have hg₂ : L.g₂ = (g₂ : ℂ) := by rw [hL.1, WeierstrassCurve.map_c₄]; simp [w165619]
  have hg₃ : L.g₃ = (g₃ : ℂ) := by rw [hL.2, WeierstrassCurve.map_c₆]; simp [w750135]
  clear_value g₂ g₃
  have hconj : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice := fun z hz => w104617 hrec L
    (by rw [hg₂, Complex.conj_ofReal]) (by rw [hg₃, Complex.conj_ofReal]) hz
  have w784894 : ∀ t : ℝ, L.weierstrassP t = ((L.weierstrassP t).re : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (by simpa using (w383217 L hconj t).symm)).symm
  have w390736 : ∀ t : ℝ, L.derivWeierstrassP t = ((L.derivWeierstrassP t).re : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (by simpa using (w251496 L hconj t).symm)).symm
  have w795422 : ∀ z ∈ L.lattice, ((2 * z.re : ℝ) : ℂ) ∈ L.lattice := fun z hz => by
    rw [← Complex.add_conj]; exact add_mem hz (hconj z hz)
  obtain ⟨r, hr0, w975158⟩ : ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) ∈ L.lattice := by
    by_contra hno
    push Not at hno
    have h1 : L.ω₁.re = 0 := by
      by_contra h; exact hno _ (mul_ne_zero two_ne_zero h) (w795422 _ L.ω₁_mem_lattice)
    have h2 : L.ω₂.re = 0 := by
      by_contra h; exact hno _ (mul_ne_zero two_ne_zero h) (w795422 _ L.ω₂_mem_lattice)
    have hp := LinearIndependent.pair_iff.1 L.indep
    obtain ⟨ha, hb⟩ := hp L.ω₂.im (-L.ω₁.im) (by
      apply Complex.ext <;> simp [Complex.real_smul, h1, h2]
      ring)
    have hω : L.ω₁ = 0 := Complex.ext h1 (by simpa using hb)
    have := (hp 1 0 (by simp [hω])).1
    norm_num at this
  have w286259 : Ω ≠ 0 := by
    rintro rfl; obtain ⟨n, hn⟩ := (w976298 r).1 w975158; exact hr0 (by simpa using hn)
  have w450326 : 0 < |Ω| := abs_pos.2 w286259
  have w522696 : ((|Ω| : ℝ) : ℂ) ∈ L.lattice := by
    refine (w976298 _).2 ?_
    rcases abs_choice Ω with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨-1, by rw [h]; simp⟩
  have hnot : ∀ t : ℝ, 0 < t → t < |Ω| → (t : ℂ) ∉ L.lattice := by
    intro t h0 h1 hmem
    obtain ⟨n, rfl⟩ := (w976298 t).1 hmem
    rcases eq_or_ne n 0 with rfl | hn
    · simp at h0
    have w860464 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have : |(n : ℝ) * Ω| = |(n : ℝ)| * |Ω| := abs_mul _ _
    rw [abs_of_pos h0] at this
    nlinarith
  set a : ℝ := |Ω| / 2 with w692773
  have ha : 0 < a := by positivity
  have w440900 : ∀ t ∈ Ioc 0 a, (t : ℂ) ∉ L.lattice := fun t ht => hnot t ht.1 (by linarith [ht.2])
  set P : ℝ → ℝ := fun x => 4 * x ^ 3 - g₂ * x - g₃ with w799076
  set f : ℝ → ℝ := fun t => (L.weierstrassP t).re with w388461
  set f' : ℝ → ℝ := fun t => (L.derivWeierstrassP t).re with w896053
  have w823673 : ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z :=
    fun z hz => by simpa using (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  have hf : ∀ t ∈ Ioc 0 a, HasDerivAt f (f' t) t := fun t ht =>
    (w823673 _ (w440900 t ht)).real_of_complex
  have w429333 : ∀ t : ℝ, (t : ℂ) ∉ L.lattice → f' t ^ 2 = P (f t) := by
    intro t ht
    have h := L.derivWeierstrassP_sq _ ht
    rw [w784894 t, w390736 t, hg₂, hg₃] at h; exact_mod_cast h
  have hsq : ∀ t ∈ Ioo 0 a, f' t ^ 2 = P (f t) := fun t ht =>
    w429333 t (w440900 t (Ioo_subset_Ioc_self ht))
  have hf' : ∀ t ∈ Ioo 0 a, f' t ≠ 0 := by
    intro t ht h0
    have hz : L.derivWeierstrassP t = 0 := by rw [w390736 t]; simpa [w896053] using h0
    have h2 := w052536 hF L (w440900 t (Ioo_subset_Ioc_self ht)) hz
    exact hnot (2 * t) (by linarith [ht.1]) (by linarith [ht.2]) (by push_cast; exact h2)
  have w143643 : ContinuousOn f' (Ioo 0 a) := by
    have hc : ContinuousOn L.derivWeierstrassP L.latticeᶜ :=
      L.differentiableOn_derivWeierstrassP.continuousOn
    exact Complex.continuous_re.comp_continuousOn (hc.comp Complex.continuous_ofReal.continuousOn
      fun t ht => w440900 t (Ioo_subset_Ioc_self ht))
  have hlim : Tendsto f (𝓝[>] 0) atTop := by
    have hE : ∀ t : ℝ, t ≠ 0 → f t = (L.weierstrassPExcept 0 t).re + (t⁻¹) ^ 2 := by
      intro t ht
      have h := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ (t : ℂ)
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero] at h
      simp only [w388461, ← h]
      simp [inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    have hc : Tendsto (fun t : ℝ => (L.weierstrassPExcept 0 t).re) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (L.weierstrassPExcept 0) ((0 : ℝ) : ℂ) := by
        simpa using (L.analyticAt_weierstrassPExcept 0).continuousAt
      have h2 := (Complex.continuous_re.continuousAt.comp
        (h1.comp Complex.continuous_ofReal.continuousAt)).tendsto
      simp only [Function.comp_def, Complex.ofReal_zero, weierstrassPExcept_zero,
        Complex.zero_re] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hi : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_inv_nhdsGT_zero
    refine (hc.add_atTop hi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hE t (ne_of_gt ht)).symm
  obtain ⟨hpos, hint, heq⟩ := w427914 ha hf hf' w143643 hsq hlim
  set e : ℝ := f a with w768611
  have w158765 : 2 * (a : ℂ) ∈ L.lattice := by
    convert w522696 using 1; simp only [w692773]; push_cast; ring
  have w073567 : (a : ℂ) ∉ L.lattice := w440900 a ⟨ha, le_rfl⟩
  have hPe : P e = 0 := by
    have h := w429333 a w073567
    rw [show f' a = 0 by simp [w896053, w914667 L w158765]] at h; linarith
  have w713276 := w816754 hF L w073567 w158765
  rw [w784894 a, hg₂] at w713276
  have hne1 : 12 * e ^ 2 - g₂ ≠ 0 := by
    intro h; apply w713276.1; simp only [w768611, w388461] at h ⊢; exact_mod_cast h
  have hne2 : g₂ - 3 * e ^ 2 ≠ 0 := by
    intro h; apply w713276.2; simp only [w768611, w388461] at h ⊢; exact_mod_cast h
  have w635035 : g₃ = 4 * e ^ 3 - g₂ * e := by simp only [w799076] at hPe; linarith
  have hΔ : W.Δ = (g₂ - 3 * e ^ 2) * (12 * e ^ 2 - g₂) ^ 2 := by
    have hc := W.c_relation
    rw [show W.c₄ = 12 * g₂ by rw [w165619]; ring, show W.c₆ = 216 * g₃ by rw [w750135]; ring,
      w635035] at hc
    linear_combination (1 / 1728 : ℝ) * hc
  have htwo : ∀ x, w526547 W x = P (x + W.b₂ / 12) := by
    intro x
    simp only [w526547, w799076, w165619, w750135, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring
  have hshift : w822358 W = 2 * ∫ y in {y | 0 < P y}, (√(P y))⁻¹ := by
    rw [w822358]
    congr 1
    simp_rw [htwo]
    exact (measurePreserving_add_right volume (W.b₂ / 12)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) (fun y => (√(P y))⁻¹) {y | 0 < P y}
  rw [hshift]
  rcases lt_or_gt_of_ne hne2 with hneg | w333509
  · have hS : {y | 0 < P y} = Ioi e := by
      ext y
      have hQ : 0 < 4 * y ^ 2 + 4 * e * y + 4 * e ^ 2 - g₂ := by nlinarith [sq_nonneg (2 * y + e)]
      have hfac : P y = (y - e) * (4 * y ^ 2 + 4 * e * y + 4 * e ^ 2 - g₂) := by
        simp only [w799076]; rw [w635035]; ring
      simp only [mem_ofPred_eq, mem_Ioi, hfac]
      rw [mul_pos_iff_of_pos_right hQ, sub_pos]
    have w436617 : ¬ 0 < W.Δ := by
      rw [hΔ]; exact not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
    rw [hS, heq, w692773]; simp only [w436617, ↓reduceIte]; ring
  · set s : ℝ := √(g₂ - 3 * e ^ 2) with w039754
    have hs : 0 < s := Real.sqrt_pos.2 w333509
    have w344415 : s ^ 2 = g₂ - 3 * e ^ 2 := Real.sq_sqrt w333509.le
    set b : ℝ := -e / 2 + s / 2 with w860044
    set c : ℝ := -e / 2 - s / 2 with w839225
    have hfac : ∀ y, P y = 4 * (y - e) * (y - b) * (y - c) := by
      intro y; simp only [w799076, w860044, w839225]; rw [w635035]; linear_combination (y - e) * w344415
    have hcb : c < b := by simp only [w860044, w839225]; linarith
    have hbe : b < e := by
      rcases lt_or_ge b e with h | h
      · exact h
      · exfalso
        rcases h.lt_or_eq with h' | h'
        · have := hpos b h'; rw [hfac] at this; simp at this
        · apply hne1
          have : 12 * e ^ 2 - g₂ = 4 * (e - b) * (e - c) := by
            simp only [w860044, w839225]; linear_combination w344415
          rw [this, h']; ring
    have hS : {y | 0 < P y} = Ioo c b ∪ Ioi e := by
      ext y
      simp only [mem_ofPred_eq, mem_union, mem_Ioo, mem_Ioi, hfac]
      constructor
      · intro h
        by_contra hn
        push Not at hn
        rcases le_or_gt y c with h1 | h1
        · have := mul_nonneg (mul_nonneg (sub_nonneg.2 hn.2) (sub_nonneg.2 (h1.trans hcb.le)))
            (sub_nonneg.2 h1)
          nlinarith
        · have h2 := hn.1 h1
          have := mul_nonneg (mul_nonneg (sub_nonneg.2 hn.2) (sub_nonneg.2 h2))
            (sub_nonneg.2 h1.le)
          nlinarith
      · rintro (⟨h1, h2⟩ | h)
        · have := mul_pos (mul_pos (sub_pos.2 (h2.trans hbe)) (sub_pos.2 h2)) (sub_pos.2 h1)
          nlinarith
        · have := mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 (hbe.trans h)))
            (sub_pos.2 ((hcb.trans hbe).trans h))
          nlinarith
    have w990265 : (fun y => (√(P y))⁻¹) = fun y => (√(4 * (y - e) * (y - b) * (y - c)))⁻¹ :=
      funext fun y => by rw [hfac]
    rw [w990265] at hint heq
    obtain ⟨w248352, heq2⟩ := w393668 hcb hbe hint
    have w853198 : 0 < W.Δ := by
      rw [hΔ]; exact mul_pos w333509 (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne1).symm)
    rw [hS, w990265, setIntegral_union _ measurableSet_Ioi w248352 hint, heq2, heq, w692773]
    · simp only [w853198, ↓reduceIte]; ring
    · exact Set.disjoint_left.2 fun y hy hy' => by
        simp only [mem_Ioo, mem_Ioi] at hy hy'; linarith [hy.2]

end w387988
