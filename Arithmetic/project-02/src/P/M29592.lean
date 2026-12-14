import P.M14088

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def w165243 (V : ValuationSubring K) (m : w911996 K →₀ ℤ) : V.ValueGroup := m.prod fun S k => S.1.sup V.valuation ^ k

theorem w559041 (V : ValuationSubring K) (S : w911996 K) : S.1.sup V.valuation ≠ 0 := by
  obtain ⟨s, hs, h0⟩ := S.2
  intro h
  have := Finset.le_sup (f := V.valuation) hs
  rw [h] at this
  exact h0 (by simpa using this)

theorem w265357 (V : ValuationSubring K) (m : w911996 K →₀ ℤ) : w165243 V m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun S _ => zpow_ne_zero _ (w559041 V S)

theorem w364307 (V : ValuationSubring K) (m m' : w911996 K →₀ ℤ) : w165243 V (m + m') = w165243 V m * w165243 V m' :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun S _ _ => zpow_add₀ (w559041 V S) _ _

theorem w109783 (V : ValuationSubring K) (n : ℕ) (m : w911996 K →₀ ℤ) : w165243 V (n • m) = w165243 V m ^ n := by
  induction n with
  | zero => simp [w165243]
  | succ n ih => rw [succ_nsmul, w364307, ih, pow_succ]

theorem v336223 {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b :=
  (pow_left_inj₀ zero_le zero_le hn).mp h

theorem v036615 {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) : a ^ n ≤ b ^ n ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le hn

theorem w829455 {D D' : v445937 K} {V : ValuationSubring K} {u u' : K} (h : v893965 D V u) (h' : v893965 D' V u') :
    v893965 (D + D') V (u * u') := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  refine ⟨n * n', n' • m + n • m', Nat.mul_pos hn hn', fun S => by simp [hm, hm']; ring, ?_⟩
  change _ = w165243 V _
  change _ = w165243 V _ at hu hu'
  rw [w364307, w109783, w109783, ← hu, ← hu', map_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm n' n]

theorem w383372 {D : v445937 K} {V : ValuationSubring K} {u u' : K} (h : v893965 D V u) (h' : v893965 D V u') :
    V.valuation u = V.valuation u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  change _ = w165243 V _ at hu hu'
  have e : n' • m = n • m' := by
    ext S
    have : ((n' • m) S : ℚ) = (n • m') S := by simp [hm, hm']; ring
    exact_mod_cast this
  apply v336223 (Nat.mul_pos hn hn').ne'
  rw [pow_mul, hu, mul_comm n n', pow_mul, hu', ← w109783, ← w109783, e]

theorem w869080 {D : v445937 K} {V : ValuationSubring K} {u u' : K} (h : v893965 D V u)
    (e : V.valuation u' = V.valuation u) : v893965 D V u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  exact ⟨n, m, hn, hm, e ▸ hu⟩

theorem w113527 {D : v445937 K} {V : ValuationSubring K} {u : K} (h : v893965 D V u) : u ≠ 0 := by
  obtain ⟨n, m, hn, -, hu⟩ := h
  rintro rfl
  exact w265357 V m (by rw [w165243, ← hu]; simp [hn.ne'])

variable [IsAlgClosed K]

theorem w211147 (D : v445937 K) (V : ValuationSubring K) : ∃ u, v893965 D V u := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, 1, 0, one_pos, by simp, by simp⟩
  | add D D' h h' => exact ⟨_, w829455 h.choose_spec h'.choose_spec⟩
  | single S q =>
    obtain ⟨a, ha⟩ := V.valuation_surjective (w165243 V (Finsupp.single S q.num))
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a q.pos
    refine ⟨u, q.den, Finsupp.single S q.num, q.pos, fun T => ?_, by rw [← map_pow, hu, ha]; rfl⟩
    by_cases h : S = T
    · subst h; simp [Rat.den_mul_eq_num]
    · simp [h]

theorem w023851 {D : v445937 K} {V : ValuationSubring K} {u : K} : v893965 D V u ↔ V.valuation u = v115716 D V :=
  ⟨fun h => w383372 h (Classical.epsilon_spec (w211147 D V)),
    w869080 (Classical.epsilon_spec (w211147 D V))⟩

theorem w828199 (D : v445937 K) (V : ValuationSubring K) : ∃ u : K, u ≠ 0 ∧ V.valuation u = v115716 D V :=
  let ⟨u, h⟩ := w211147 D V
  ⟨u, w113527 h, w023851.mp h⟩

theorem w781220 (D : v445937 K) (V : ValuationSubring K) : v115716 D V ≠ 0 := by
  obtain ⟨u, h0, h⟩ := w828199 D V
  rw [← h]; simpa using h0

theorem w849682 (D : v445937 K) (V : ValuationSubring K) : 0 < v115716 D V := zero_lt_iff.mpr (w781220 D V)

theorem w962835 (D D' : v445937 K) (V : ValuationSubring K) : v115716 (D + D') V = v115716 D V * v115716 D' V := by
  obtain ⟨u, h⟩ := w211147 D V
  obtain ⟨u', h'⟩ := w211147 D' V
  rw [← w023851.mp (w829455 h h'), map_mul, w023851.mp h, w023851.mp h']

theorem w402296 (V : ValuationSubring K) : v115716 (0 : v445937 K) V = 1 := by
  have := w962835 (0 : v445937 K) 0 V
  rw [add_zero] at this
  exact (mul_eq_left₀ (w781220 _ V)).mp this.symm

theorem w176966 (D : v445937 K) (V : ValuationSubring K) : v115716 (-D) V = (v115716 D V)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← w962835, neg_add_cancel, w402296])

theorem w247293 (D D' : v445937 K) (V : ValuationSubring K) : v115716 (D - D') V = v115716 D V / v115716 D' V := by
  rw [sub_eq_add_neg, w962835, w176966, div_eq_mul_inv]

theorem w369150 (n : ℕ) (D : v445937 K) (V : ValuationSubring K) : v115716 ((n : ℚ) • D) V = v115716 D V ^ n := by
  induction n with
  | zero => simp [w402296]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, w962835, ih, pow_succ]

theorem w268115 {ι : Type} (s : Finset ι) (D : ι → v445937 K) (V : ValuationSubring K) :
    v115716 (∑ i ∈ s, D i) V = ∏ i ∈ s, v115716 (D i) V := by
  induction s using Finset.induction_on with
  | empty => simp [w402296]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, w962835, ih]

theorem w622667 {σ : Type} [Fintype σ] (M : σ → v445937 K) (α : σ →₀ ℕ) (V : ValuationSubring K) :
    v115716 (mono M α) V = ∏ i, v115716 (M i) V ^ α i := by
  simp only [mono, w268115, w369150]

theorem w016847 (S : w911996 K) (V : ValuationSubring K) : v115716 (Finsupp.single S 1) V = S.1.sup V.valuation := by
  obtain ⟨a, ha⟩ := V.valuation_surjective (S.1.sup V.valuation)
  rw [← ha]
  refine (w023851.mp ⟨1, Finsupp.single S 1, one_pos, fun T => ?_, by simp [ha]⟩).symm
  by_cases h : S = T
  · subst h; simp
  · simp [h]

omit [IsAlgClosed K] in
theorem w890947 {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) :
    ∃ S : w911996 K, S.1 = Finset.univ.image s ∧ v500975 s = Finsupp.single S 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, by simp, hi⟩
  exact ⟨⟨_, this⟩, rfl, dif_pos this⟩

theorem w546479 {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) (V : ValuationSubring K) :
    v115716 (v500975 s) V = Finset.univ.sup fun i => V.valuation (s i) := by
  obtain ⟨S, h1, h2⟩ := w890947 h
  rw [h2, w016847, h1, Finset.sup_image]; rfl

theorem w508209 {D : v445937 K} : w618655 L Ω D ↔ ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → V.valuation s ≤ v115716 D V := by
  refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun V _ => ⟨fun h => ?_, fun h u hu => ?_⟩
  · obtain ⟨u, hu⟩ := w211147 D V
    have := (V.valuation_le_one_iff _).mpr (h u hu)
    rwa [map_div₀, w023851.mp hu, div_le_one₀ (w849682 D V)] at this
  · rwa [← V.valuation_le_one_iff, map_div₀, w023851.mp hu, div_le_one₀ (w849682 D V)]

theorem w890136 : w618655 L Ω (0 : v445937 K) := w508209.mpr ⟨1, one_ne_zero, fun V _ => by simp [w402296]⟩

theorem w303384 {D D' : v445937 K} (h : w618655 L Ω D) (h' : w618655 L Ω D') : w618655 L Ω (D + D') := by
  obtain ⟨s, h0, hs⟩ := w508209.mp h
  obtain ⟨s', w918091, hs'⟩ := w508209.mp h'
  exact w508209.mpr ⟨s * s', mul_ne_zero h0 w918091, fun V hV => by
    rw [map_mul, w962835]; exact mul_le_mul' (hs V hV) (hs' V hV)⟩

theorem w658471 {q : ℚ} (hq : 0 ≤ q) {D : v445937 K} (h : w618655 L Ω D) : w618655 L Ω (q • D) := by
  obtain ⟨s, h0, hs⟩ := w508209.mp h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.pos
  refine w508209.mpr ⟨u, ?_, fun V hV => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ h0 (by rw [← hu]; simp [q.den_nz])
  · have e : (q.den : ℚ) • q • D = (q.num.toNat : ℚ) • D := by
      rw [smul_smul, Rat.den_mul_eq_num]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    rw [← v036615 q.den_nz, ← map_pow, hu, ← w369150, e, w369150, map_pow]
    exact pow_le_pow_left' (hs V hV) _

omit [IsAlgClosed K] in
theorem w694117.v957874 {D D' : v445937 K} (h : w694117 L Ω D D') : w900565 L Ω D D' := ⟨1, one_ne_zero, fun V hV => by simp [h V hV]⟩

omit [IsAlgClosed K] in
theorem w900565.rfl {D : v445937 K} : w900565 L Ω D D := w694117.v957874 fun _ _ => Eq.refl _

omit [IsAlgClosed K] in
theorem w900565.symm {D D' : v445937 K} (h : w900565 L Ω D D') : w900565 L Ω D' D := by
  obtain ⟨s, h0, hs⟩ := h
  refine ⟨s⁻¹, inv_ne_zero h0, fun V hV => ?_⟩
  rw [hs V hV, map_inv₀, inv_mul_cancel_left₀ (by simpa using h0)]

omit [IsAlgClosed K] in
theorem w900565.trans {D D' D'' : v445937 K} (h : w900565 L Ω D D') (h' : w900565 L Ω D' D'') : w900565 L Ω D D'' := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', w918091, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 w918091, fun V hV => by rw [hs V hV, hs' V hV, map_mul, mul_assoc]⟩

theorem w900565.add {D D' E E' : v445937 K} (h : w900565 L Ω D D') (h' : w900565 L Ω E E') : w900565 L Ω (D + E) (D' + E') := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', w918091, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 w918091, fun V hV => by
    rw [w962835, w962835, hs V hV, hs' V hV, map_mul, mul_mul_mul_comm]⟩

theorem w900565.v480196 {D D' : v445937 K} (h : w900565 L Ω D D') : w900565 L Ω (-D) (-D') := by
  have := h.symm.add (w900565.rfl (D := -D - D'))
  convert this using 1 <;> abel

theorem w900565.v121055 {D D' E E' : v445937 K} (h : w900565 L Ω D D') (h' : w900565 L Ω E E') : w900565 L Ω (D - E) (D' - E') := by
  simpa only [sub_eq_add_neg] using h.add h'.v480196

theorem w900565.v078602 {ι : Type} (s : Finset ι) {D D' : ι → v445937 K} (h : ∀ i ∈ s, w900565 L Ω (D i) (D' i)) :
    w900565 L Ω (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using w900565.rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem w900565.w243037 {D D' : v445937 K} (h : w900565 L Ω D D') (h' : w618655 L Ω D') : w618655 L Ω D := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', w918091, hs'⟩ := w508209.mp h'
  exact w508209.mpr ⟨s * s', mul_ne_zero h0 w918091, fun V hV => by
    rw [hs V hV, map_mul]; exact mul_le_mul' le_rfl (hs' V hV)⟩

theorem w900565.w674260 {D D' : v445937 K} (h : w900565 L Ω D D') : w618655 L Ω (D - D') :=
  (h.v121055 w900565.rfl).w243037 (by simpa using w890136)

variable {t : Ω} {x : K} {B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ}

theorem w900565.right (hB : w706670 L t x B) {D D' : v445937 K} (h : w900565 L Ω D D') (E : v445937 K) : B E D = B E D' := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E E' a b => simp [a, b]
  | single S q =>
    have h1 := hB.w301740 S _ h.w674260
    have h2 := hB.w301740 S _ h.symm.w674260
    rw [map_sub] at h1 h2
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1; linarith

theorem w900565.both (hB : w706670 L t x B) {D D' E E' : v445937 K} (h : w900565 L Ω D D') (h' : w900565 L Ω E E') :
    B D E = B D' E' := by
  rw [h'.right hB, hB.symm, h.right hB, hB.symm]

end w439130.w893729.w657597
