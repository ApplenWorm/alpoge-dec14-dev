module
public import P.M84017
public import P.M74125

@[expose] public section

noncomputable section

namespace w439130.V.w564828.v879065.w456054
open NumberField Module w351061 Filter Matrix

theorem w693691 {L : Type} [Field L] {s s' : ℕ} (P : Matrix (Fin s') (Fin s) L)
    (Q : Matrix (Fin s) (Fin s') L) (h : Q * P = 1) : ∃ σ : Fin s → Fin s', (P.submatrix σ id).det ≠ 0 := by
  classical
  obtain ⟨b, hbt, w477261, hli⟩ := exists_linearIndependent L (Set.range fun k => P k)
  have htop : Submodule.span L (Set.range fun k => P k) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    have w573381 : v = Matrix.vecMul (Matrix.vecMul v Q) P := by
      rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
    rw [w573381, Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle : (⊤ : Submodule L (Fin s → L)) ≤ Submodule.span L (Set.range ((↑) : b → Fin s → L)) := by
    rw [Subtype.range_coe, w477261, htop]
  let B := Basis.mk hli hle
  let e : Fin s ≃ b := (B.indexEquiv (Pi.basisFun L (Fin s))).symm
  have hmem : ∀ k, ∃ i, P i = (e k : Fin s → L) := fun k => hbt (e k).2
  choose σ hσ using hmem
  refine ⟨σ, ?_⟩
  have hrows : LinearIndependent L fun k => (P.submatrix σ id) k := by
    have : (fun k => (P.submatrix σ id) k) = fun k => ((e k : b) : Fin s → L) := by
      funext k; rw [← hσ k]; rfl
    rw [this]
    exact hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)).ne_zero

theorem v948391 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem v934963 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) :
    D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem v513565 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    D (x ^ n) / x ^ n = n * (D x / x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, v948391 D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem v019585 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (k : ℤ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, v513565 D hx]
    push_cast
    ring
  · rw [_root_.zpow_neg, zpow_natCast, v934963 D (pow_ne_zero n hx), v513565 D hx]
    push_cast
    ring

theorem w237267 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {a g : K} (ha : a ≠ 0) (hg : g ≠ 0) (k : ℤ) :
    D (a / g ^ k) / (a / g ^ k) = D a / a - k * (D g / g) := by
  rw [show a / g ^ k = a * (g ^ k)⁻¹ from div_eq_mul_inv _ _, v948391 D ha (inv_ne_zero (zpow_ne_zero k hg)), v934963 D (zpow_ne_zero k hg),
    v019585 D hg]
  ring

theorem w896831 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {g : K} (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    D g / g = (1 + g) / g * (D (1 + g) / (1 + g)) := by
  rw [map_add, Derivation.map_one_eq_zero, zero_add]
  field_simp


theorem w910200 {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem w423420 (ext : w850248.w469660) {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']
    (κ : IntermediateField ℚ K) (κ' : IntermediateField ℚ K') {s : ℕ} (T : Fin s → K)
    (hT : IsTranscendenceBasis κ T) (D : Fin s → Derivation ℚ K K) (w675665 : ∀ a, ∀ x ∈ κ, D a x = 0)
    (w296089 : ∀ a c, D a (T c) = if a = c then 1 else 0) (j : K →+* K') (hj : ∀ x ∈ κ, j x ∈ κ')
    (δ : Derivation ℚ K' K') (hδ : ∀ x ∈ κ', δ x = 0) (x : K) :
    δ (j x) = ∑ a, δ (j (T a)) * j (D a x) := by
  letI : Algebra K K' := j.toAlgebra
  let f : K →ₗ[ℚ] K' :=
    { toFun := fun y => δ (j y) - ∑ a, δ (j (T a)) * j (D a y)
      map_add' := fun y z => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun q y => by
        simp only [map_smul, map_rat_smul, RingHom.id_apply, mul_smul_comm, ← Finset.smul_sum, smul_sub] }
  let d : Derivation ℚ K K' := Derivation.mk' f fun y z => by
    show δ (j (y * z)) - ∑ a, δ (j (T a)) * j (D a (y * z)) =
      j y * (δ (j z) - ∑ a, δ (j (T a)) * j (D a z)) + j z * (δ (j y) - ∑ a, δ (j (T a)) * j (D a y))
    have h1 : ∀ a, δ (j (T a)) * j (D a (y * z)) =
        j y * (δ (j (T a)) * j (D a z)) + j z * (δ (j (T a)) * j (D a y)) := by
      intro a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have w336326 : ∀ y ∈ κ, d y = 0 := by
    intro y hy
    show δ (j y) - ∑ a, δ (j (T a)) * j (D a y) = 0
    simp [hδ _ (hj y hy), w675665 _ y hy]
  have w404670 : ∀ c, d (T c) = 0 := by
    intro c
    show δ (j (T c)) - ∑ a, δ (j (T a)) * j (D a (T c)) = 0
    simp only [w296089, apply_ite j, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self]
  have hd : d = 0 := ext K κ K' (Fin s) T hT d w336326 w404670
  have := congrArg (fun d : Derivation ℚ K K' => d x) hd
  exact sub_eq_zero.1 this

theorem v139665 (ext : w850248.w469660) {K K' : Type} [Field K] [CharZero K] [Field K']
    [CharZero K'] (κ : IntermediateField ℚ K) (κ' : IntermediateField ℚ K') {s s' : ℕ} (T : Fin s → K)
    (hT : IsTranscendenceBasis κ T) (T' : Fin s' → K') (hT' : IsTranscendenceBasis κ' T')
    (D' : Fin s' → Derivation ℚ K' K') (w630283 : ∀ b, ∀ x ∈ κ', D' b x = 0)
    (w059073 : ∀ b c, D' b (T' c) = if b = c then 1 else 0) (j : K →+* K') (hj : ∀ x ∈ κ, j x ∈ κ')
    (hκ : ∀ y ∈ κ', ∃ x ∈ κ, j x = y) :
    ∃ N : Matrix (Fin s) (Fin s') K', N * Matrix.of (fun b a => D' b (j (T a))) = 1 := by
  classical
  let g : κ →+* κ' := (j.comp (algebraMap κ K)).codRestrict κ' fun x => hj x x.2
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hκ y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hcomp : (algebraMap κ' K').comp g = j.comp (algebraMap κ K) := by
    ext x
    rfl
  have hind : AlgebraicIndependent κ' (j ∘ T) := AlgebraicIndependent.ringHom_of_comp_eq g j hT.1 hg j.injective hcomp
  obtain ⟨t, hst, hbasis⟩ := exists_isTranscendenceBasis_superset (hind.to_subtype_range)
  obtain ⟨Δ, w695307, w760243⟩ := w850248.w207820 K' κ' t ((↑) : t → K') hbasis
  let ta : Fin s → t := fun a => ⟨j (T a), hst ⟨a, rfl⟩⟩
  have w354342 : ∀ δ : Derivation ℚ K' K', (∀ x ∈ κ', δ x = 0) → ∀ x, δ x = ∑ b, δ (T' b) * D' b x := by
    intro δ hδ x
    have w336326 : ∀ y ∈ κ', (δ - ∑ b, δ (T' b) • D' b) y = 0 := by
      intro y hy
      simp [w910200, hδ y hy, w630283 _ y hy]
    have w404670 : ∀ c, (δ - ∑ b, δ (T' b) • D' b) (T' c) = 0 := by
      intro c
      simp [w910200, w059073]
    have h0 := ext K' κ' K' (Fin s') T' hT' (δ - ∑ b, δ (T' b) • D' b) w336326 w404670
    have := congrArg (fun d : Derivation ℚ K' K' => d x) h0
    simpa [sub_eq_zero, w910200] using this
  refine ⟨Matrix.of fun a b => Δ (ta a) (T' b), ?_⟩
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [← w354342 (Δ (ta a)) (w695307 (ta a)) (j (T c)), show j (T c) = ((ta c : t) : K') from rfl, w760243]
  by_cases hac : a = c
  · subst hac
    simp
  · rw [if_neg, if_neg hac]
    intro h
    exact hac (hind.injective (congrArg Subtype.val h))

theorem w537200 (x : ℚ) : w351061.ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [w351061.ht, Module.finrank_self, Nat.cast_one, div_one, ← Rat.mulHeight₁_eq_max]
  rfl

theorem w283570 (x : ℚ) : Real.log ((x.num.natAbs * x.den : ℕ) : ℝ) ≤ 2 * w351061.ht x := by
  rw [w537200]
  have hd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  rcases eq_or_ne x.num.natAbs 0 with h0 | h0
  · have w783849 : Real.log ((x.num.natAbs * x.den : ℕ) : ℝ) = 0 := by
      rw [h0, zero_mul, Nat.cast_zero, Real.log_zero]
    rw [w783849]
    have : (1 : ℝ) ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by
      exact_mod_cast le_trans x.den_pos (le_max_right _ _)
    linarith [Real.log_nonneg this]
  have hn : (0 : ℝ) < x.num.natAbs := by exact_mod_cast Nat.pos_of_ne_zero h0
  rw [Nat.cast_mul, Real.log_mul hn.ne' hd.ne', two_mul]
  have h1 : ((x.num.natAbs : ℕ) : ℝ) ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have h2 : ((x.den : ℕ) : ℝ) ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  linarith [Real.log_le_log hn h1, Real.log_le_log hd h2]

theorem w644862 {n : ℕ} (hn : 0 < n) : w351061.ht (n : ℚ) = Real.log n := by
  rw [w537200, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, max_eq_left hn]

theorem w133329 (q : ℕ) [Fact q.Prime] {x : ℚ} (hx : x ≠ 0) :
    |padicValRat q x| ≤ (padicValNat q (x.num.natAbs * x.den) : ℤ) := by
  have hn : x.num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.2 hx
  rw [padicValNat.mul hn x.den_nz, padicValRat, padicValInt, Nat.cast_add, abs_le]
  constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℤ) ≤ padicValNat q x.num.natAbs),
    (Nat.cast_nonneg _ : (0 : ℤ) ≤ padicValNat q x.den)]

theorem w059795 (q : ℕ) [Fact q.Prime] {x : ℚ} (hx : x ≠ 0) (h : padicValRat q x ≠ 0) :
    q ∣ x.num.natAbs * x.den := by
  have hn : x.num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.2 hx
  refine dvd_of_one_le_padicValNat ?_
  have := w133329 q hx
  have h1 : 0 < |padicValRat q x| := abs_pos.2 h
  omega

theorem w817955 (q : ℕ) [Fact q.Prime] {a N : ℕ} (hN : N ≠ 0) (h : a ∣ N) :
    padicValNat q a ≤ padicValNat q N := by
  have ha : a ≠ 0 := fun h0 => hN (Nat.eq_zero_of_zero_dvd (h0 ▸ h))
  rw [← Nat.factorization_def a Fact.out, ← Nat.factorization_def N Fact.out]
  exact (Nat.factorization_le_iff_dvd ha hN).2 h q

theorem w082821 (q : ℕ) [Fact q.Prime] (N : ℕ) :
    padicValNat q (∏ p ∈ N.primeFactors, p) = if q ∈ N.primeFactors then 1 else 0 := by
  have w713276 : ∀ p ∈ N.primeFactors, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← Nat.factorization_def _ Fact.out, Nat.factorization_prod w713276, Finsupp.finset_sum_apply]
  rw [Finset.sum_congr rfl fun p hp => by rw [(Nat.prime_of_mem_primeFactors hp).factorization]]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem w959417 (N R : ℕ) :
    (R : ℝ) * ∑ p ∈ N.primeFactors with R < N.factorization p, Real.log p ≤ Real.log N := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.mul_sum]
  calc ∑ p ∈ N.primeFactors with R < N.factorization p, (R : ℝ) * Real.log p
      ≤ ∑ p ∈ N.primeFactors with R < N.factorization p, (N.factorization p : ℝ) * Real.log p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_filter.1 hp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp'.2.le)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp'.1).one_lt.le))
    _ ≤ ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))

theorem w553462 (values : v786994.w189488) {U : Ultrafilter ℕ} {J : ℕ → ℝ} (𝔸 : w946322 U J fun _ => ℚ)
    (z : 𝔸.L) (k : ℤ) : ∀ᶠ i in U, 𝔸.val i (z ^ k) = 𝔸.val i z ^ k := by
  obtain ⟨-, -, hinv, -, -, w217862, -⟩ := values U J (fun _ => ℚ) 𝔸
  have w462571 : ∀ n : ℕ, ∀ᶠ i in U, 𝔸.val i (z ^ n) = 𝔸.val i z ^ n := by
    intro n
    filter_upwards [w217862 ℕ (Finset.range n) fun _ => z] with i hi
    simpa [Finset.prod_const, Finset.card_range] using hi.2
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using w462571 n
  · filter_upwards [w462571 n, hinv (z ^ n)] with i h1 h2
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, h2, h1]

theorem w256205 (N : ℕ) : ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ) ≠ 0 := by
  have : 0 < ∏ p ∈ N.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast this.ne'

theorem w698467 (q : ℕ) [Fact q.Prime] (N : ℕ) :
    padicValRat q ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ) = if q ∈ N.primeFactors then 1 else 0 := by
  rw [padicValRat.of_nat, w082821]
  split_ifs <;> simp

theorem w054501 (q : ℕ) [hq : Fact q.Prime] (N : ℕ) : q ∣ ∏ p ∈ N.primeFactors, p ↔ q ∈ N.primeFactors := by
  constructor
  · intro h
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finset_prod_iff hq.out.prime _).1 h
    rwa [(Nat.prime_dvd_prime_iff_eq hq.out (Nat.prime_of_mem_primeFactors hp)).1 hqp]
  · exact fun h => Finset.dvd_prod_of_mem _ h

theorem w156593 (q : ℕ) [hq : Fact q.Prime] {N : ℕ} (w419551 : q ∈ N.primeFactors) :
    padicNorm q (1 + ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ)) = 1 := by
  have h : (1 + ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ)) = ((1 + ∏ p ∈ N.primeFactors, p : ℕ) : ℚ) := by push_cast; ring
  rw [h, padicNorm.nat_eq_one_iff]
  intro hdvd
  exact hq.out.not_dvd_one ((Nat.dvd_add_right ((w054501 q N).2 w419551)).1 (by simpa [add_comm] using hdvd))

theorem w261116 (q : ℕ) [hq : Fact q.Prime] {N : ℕ} (w419551 : q ∈ N.primeFactors) :
    padicNorm q ((1 + ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ)) / ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ)) ≤ q := by
  rw [padicNorm.div, w156593 q w419551, padicNorm.eq_zpow_of_nonzero (w256205 N),
    w698467, if_pos w419551]
  simp

theorem w114868 (q : ℕ) [Fact q.Prime] {x : ℚ} (hx : x ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (hdvd : x.num.natAbs * x.den ∣ N) :
    padicNorm q (x / ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ) ^ padicValRat q x) = 1 := by
  have hu := w256205 N
  rw [padicNorm.eq_zpow_of_nonzero (div_ne_zero hx (zpow_ne_zero _ hu)), padicValRat.div hx (zpow_ne_zero _ hu),
    padicValRat.zpow, w698467]
  by_cases hk : padicValRat q x = 0
  · simp [hk]
  · have hq : q ∈ N.primeFactors :=
      Nat.mem_primeFactors.2 ⟨Fact.out, (w059795 q hx hk).trans hdvd, hN⟩
    rw [if_pos hq, mul_one, sub_self, neg_zero, zpow_zero]

theorem w212057 {Φ : Type} [Fintype Φ] (R : ℕ) (f : Φ → ℚ) : ∃ (u : ℕ) (B : Finset Nat.Primes), 0 < u ∧
    ((∀ φ, f φ ≠ 0) → Real.log u ≤ 2 * ∑ φ, ht (f φ) ∧ R * ∑ q ∈ B, Real.log (q : ℕ) ≤ 2 * ∑ φ, ht (f φ) ∧
      ∀ q ∉ B, (∀ φ, |padicValRat q (f φ)| ≤ R ∧ padicNorm q (f φ / (u : ℚ) ^ padicValRat q (f φ)) = 1) ∧
        ((∀ φ, padicValRat q (f φ) = 0) ∨ padicNorm q (1 + (u : ℚ)) = 1 ∧ padicNorm q ((1 + (u : ℚ)) / u) ≤ (q : ℕ))) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∏ φ, (f φ).num.natAbs * (f φ).den := ⟨_, rfl⟩
  have hu : 0 < ∏ p ∈ N.primeFactors, p := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨∏ p ∈ N.primeFactors, p, (N.primeFactors.filter fun p => R < N.factorization p).subtype Nat.Prime, hu,
    fun hf => ?_⟩
  have w713276 : ∀ φ, (f φ).num.natAbs * (f φ).den ≠ 0 := fun φ =>
    mul_ne_zero (by simpa using Rat.num_ne_zero.2 (hf φ)) (f φ).den_nz
  have w595136 : N ≠ 0 := hN ▸ Finset.prod_ne_zero_iff.2 fun φ _ => w713276 φ
  have hdvd : ∀ φ, (f φ).num.natAbs * (f φ).den ∣ N := fun φ => hN ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ φ)
  have w463900 : Real.log N ≤ 2 * ∑ φ, ht (f φ) := by
    rw [hN, Nat.cast_prod, Real.log_prod fun φ _ => Nat.cast_ne_zero.2 (w713276 φ), Finset.mul_sum]
    exact Finset.sum_le_sum fun φ _ => w283570 _
  refine ⟨(Real.log_le_log (Nat.cast_pos.2 hu)
    (Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero w595136) (Nat.prod_primeFactors_dvd N)))).trans w463900, ?_,
    fun q hq => ?_⟩
  · refine le_trans (le_of_eq (congrArg ((R : ℝ) * ·) ?_)) ((w959417 N R).trans w463900)
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p) fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hR : padicValNat q N ≤ R := by
    by_contra h
    refine hq (Finset.mem_subtype.2 (Finset.mem_filter.2
      ⟨Nat.mem_primeFactors.2 ⟨q.2, dvd_of_one_le_padicValNat (by omega), w595136⟩, ?_⟩))
    rw [Nat.factorization_def N q.2]
    omega
  refine ⟨fun φ => ⟨(w133329 q (hf φ)).trans
    (Nat.cast_le.2 ((w817955 q w595136 (hdvd φ)).trans hR)), w114868 q (hf φ) w595136 (hdvd φ)⟩, ?_⟩
  by_cases hmem : (q : ℕ) ∈ N.primeFactors
  · exact .inr ⟨w156593 q hmem, w261116 q hmem⟩
  · refine .inl fun φ => by_contra fun h => hmem ?_
    exact Nat.mem_primeFactors.2 ⟨q.2, (w059795 q (hf φ) h).trans (hdvd φ), w595136⟩

theorem w948611 {Φ τ : Type} {E B : Finset Nat.Primes} {Λ : ℝ} {R : ℕ} {f : Φ → ℚ} {u : ℚ} {m : Φ → τ → ℚ}
    {m₁ : τ → ℚ} (arch : ∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ)
    (w757149 : ∀ q : Nat.Primes, q ∈ E ∨ q ∈ B → ∀ φ a, padicNorm q (m φ a) ≤ 1)
    (unit : ∀ (q : Nat.Primes) φ (k : ℤ), |k| ≤ R → padicNorm q (f φ / u ^ k) = 1 → ∀ a,
      padicNorm q (m φ a - k * ((1 + u) / u * m₁ a)) ≤ 1)
    (one : ∀ q : Nat.Primes, padicNorm q (1 + u) = 1 → ∀ a, padicNorm q (m₁ a) ≤ 1)
    (good : ∀ q ∉ B, (∀ φ, |padicValRat q (f φ)| ≤ R ∧ padicNorm q (f φ / u ^ padicValRat q (f φ)) = 1) ∧
      ((∀ φ, padicValRat q (f φ) = 0) ∨ padicNorm q (1 + u) = 1 ∧ padicNorm q ((1 + u) / u) ≤ (q : ℕ))) :
    w545283 E Λ f m := by
  refine ⟨arch, fun q => ?_⟩
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have zero : padicNorm q 0 ≤ (q : ℕ) := by
    rw [padicNorm.zero]
    exact Nat.cast_nonneg _
  by_cases hq : q ∈ E ∨ q ∈ B
  · exact ⟨0, fun _ => rfl, fun _ => zero, fun φ a => by simpa using w757149 q hq φ a⟩
  obtain ⟨h₁, h₂ | ⟨h₂, h₃⟩⟩ := good q fun h => hq (.inr h)
  · refine ⟨0, fun _ => rfl, fun _ => zero, fun φ a => ?_⟩
    simpa [h₂ φ] using unit q φ _ (h₁ φ).1 (h₁ φ).2 a
  · refine ⟨fun a => (1 + u) / u * m₁ a, fun h => absurd (.inl h) hq, fun a => ?_,
      fun φ a => unit q φ _ (h₁ φ).1 (h₁ φ).2 a⟩
    rw [padicNorm.mul]
    exact (mul_le_mul h₃ (one q h₂ a) (padicNorm.nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _)

theorem w124169 (free : w139311) (𝒮 : w192698) (Y : w156643 𝒮) (S : Finset Y.K) (E : ℕ → Finset Nat.Primes)
    (η ε : ℝ) (hε : 0 < ε) (hE : ∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) :
    ∃ e : Matrix (Fin Y.s) (Fin Y.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ a, ∀ f ∈ S, f ≠ 0 →
      |(𝒮.𝔸.val i ((e *ᵥ Y.w628129 Y.D f) a) : ℝ)| ≤ Real.exp ((η + ε) * 𝒮.J i) ∧
      ∀ q : Nat.Primes, q ∈ E i ∨ padicNorm q (𝒮.𝔸.val i (Y.ι f)) = 1 →
        padicNorm q (𝒮.𝔸.val i ((e *ᵥ Y.w628129 Y.D f) a)) ≤ 1 := by
  classical
  have hT : ∀ i (c : ℤ), Y.T i ≠ c := fun i c h => by
    have := Y.dual i i
    rw [if_pos rfl, h, Derivation.map_intCast] at this
    exact zero_ne_one this
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset Y.K, ∀ f, f ∈ Φ ↔
      (f ∈ S ∨ ∃ i, f = Y.T i ∨ f = 1 + Y.T i ∨ f = 1 + (Y.T i)⁻¹) ∧ f ≠ 0 :=
    ⟨(S ∪ Finset.univ.biUnion fun i => {Y.T i, 1 + Y.T i, 1 + (Y.T i)⁻¹}).filter (· ≠ 0), fun f => by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]⟩
  have level : Y.w302273 Φ := by
    refine ⟨fun f hf => ((hΦ f).1 hf).2, fun i => ⟨(hΦ _).2 ⟨.inr ⟨i, .inl rfl⟩, by simpa using hT i 0⟩,
      (hΦ _).2 ⟨.inr ⟨i, .inr (.inl rfl)⟩, fun h => hT i (-1) ?_⟩,
      (hΦ _).2 ⟨.inr ⟨i, .inr (.inr rfl)⟩, fun h => hT i (-1) ?_⟩⟩⟩
    · rw [Int.cast_neg, Int.cast_one]
      exact eq_neg_of_add_eq_zero_right h
    · rw [Int.cast_neg, Int.cast_one, ← inv_inv (Y.T i), eq_neg_of_add_eq_zero_right h, inv_neg, inv_one]
  obtain ⟨e, he, short⟩ := free ⟨𝒮.U, 𝒮.J, 𝒮.tendsto, 𝒮.𝔸, E, η, hE⟩
    ⟨Y.K, Y.ι, Y.κ, Y.mem_iff, Y.w069986, Y.fg, Y.s, Y.T, Y.basis, Y.D, Y.vertical, Y.dual⟩ Φ level ε hε
  refine ⟨e, he, eventually_all.2 fun a => (short a).mono fun i hi f hf h0 => ⟨?_, fun q hq => ?_⟩⟩
  · exact hi none f ((hΦ f).2 ⟨.inl hf, h0⟩) fun _ h => nomatch h
  · have h : ((padicNorm q (𝒮.𝔸.val i ((e *ᵥ Y.w628129 Y.D f) a)) : ℚ) : ℝ) ≤ 1 := by
      refine hi (some q) f ((hΦ f).2 ⟨.inl hf, h0⟩) fun q' h hq' => ?_
      obtain rfl := Option.some.inj h
      show ((padicNorm q (𝒮.𝔸.val i (Y.ι f)) : ℚ) : ℝ) = 1
      rw [hq.resolve_left hq', Rat.cast_one]
    exact_mod_cast h

theorem w520211 (ext : w850248.w469660) {𝒮 : w192698} (Y Z : w156643 𝒮) (j : Y.K →+* Z.K)
    (hj : ∀ x, Z.ι (j x) = Y.ι x) (e' : Matrix (Fin Z.s) (Fin Z.s) 𝒮.𝔸.L) (w681963 : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin Y.s) (Fin Y.s) 𝒮.𝔸.L) (σ : Fin Y.s → Fin Z.s), e.det ≠ 0 ∧
      ∀ f a, (e *ᵥ Y.w628129 Y.D f) a = (e' *ᵥ Z.w628129 Z.D (j f)) (σ a) := by
  have hκ : ∀ x ∈ Y.κ, j x ∈ Z.κ := fun x hx => (Z.mem_iff _).2 (by rw [hj]; exact (Y.mem_iff x).1 hx)
  have w069986 : ∀ y ∈ Z.κ, ∃ x ∈ Y.κ, j x = y := fun y hy => by
    obtain ⟨x, hx⟩ := Y.w069986 _ ((Z.mem_iff y).1 hy)
    exact ⟨x, (Y.mem_iff x).2 (by rw [hx]; exact (Z.mem_iff y).1 hy), Z.ι.injective ((hj x).trans hx)⟩
  obtain ⟨N, hN⟩ := v139665 ext Y.κ Z.κ Y.T Y.basis Z.T Z.basis Z.D Z.vertical Z.dual j hκ w069986
  obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin Z.s) (Fin Y.s) Z.K, c = Matrix.of fun b a => Z.D b (j (Y.T a)) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ := w693691 (e' * c.map Z.ι) (N.map Z.ι * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ w681963.isUnit, ← Matrix.map_mul, hc, hN,
      Matrix.map_one _ (map_zero _) (map_one _)])
  refine ⟨_, σ, hσ, fun f a => ?_⟩
  have chain : Z.w628129 Z.D (j f) = c.map Z.ι *ᵥ Y.w628129 Y.D f := by
    funext b
    rw [w156643.w628129, w423420 ext Y.κ Z.κ Y.T Y.basis Y.D Y.vertical Y.dual j hκ (Z.D b) (Z.vertical b) f,
      Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_div_assoc, map_mul, ← map_div₀, hj, hc]
    rfl
  rw [chain, Matrix.mulVec_mulVec]
  rfl

end w439130.V.w564828.v879065.w456054

namespace w439130.V.w564828.v879065
open w351061 Filter Matrix w456054

theorem w816027 : w648150 := by
  intro values ext adjoin free 𝒮 Y Φ E η hΦ hη hE
  classical
  obtain ⟨hq, hneg, hinv, w713276, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  choose C hC using fun f : Φ => 𝒮.𝔸.bounded (Y.ι f)
  obtain ⟨R, hR⟩ := exists_nat_gt (max 0 (4 * (∑ f, C f) / η))
  have w221876 : (0 : ℝ) < R := (le_max_left _ _).trans_lt hR
  have w362179 : 4 * ∑ f, C f ≤ R * η := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hR.le)
  choose u B hu hB using fun i => w212057 R fun f : Φ => 𝒮.𝔸.val i (Y.ι f)
  have hB' := (eventually_all.2 fun f : Φ => w713276 _ ((map_ne_zero Y.ι).2 (hΦ f f.2))).mono hB
  have hH : ∀ᶠ i in 𝒮.U, ∑ f : Φ, ht (𝒮.𝔸.val i (Y.ι f)) ≤ (∑ f, C f) * 𝒮.J i :=
    (eventually_all.2 hC).mono fun i hi => by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun f _ => hi f
  obtain ⟨y, hy⟩ := 𝒮.𝔸.complete (fun i => (u i : ℚ)) (2 * ∑ f, C f) (by
    filter_upwards [hB', hH] with i h₁ h₂
    rw [w644862 (hu i)]
    linarith [h₁.1])
  obtain ⟨Z, j, g', hj, hg', -⟩ := adjoin 𝒮 Y Unit fun _ => y
  obtain ⟨g, hg⟩ : ∃ g : Z.K, Z.ι g = y := ⟨_, hg' ()⟩
  have w313712 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (1 + y) = 1 + u i := by
    filter_upwards [𝒮.𝔸.val_add 1 y, 𝒮.𝔸.val_one, hy] with i h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have w579418 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by simpa using hq 0
  have hg0 : g ≠ 0 := fun h => by
    obtain ⟨i, h₁, h₂⟩ := (hy.and w579418).exists
    rw [← hg, h, map_zero, h₂] at h₁
    exact (hu i).ne (by exact_mod_cast h₁)
  have hg1 : 1 + g ≠ 0 := fun h => by
    obtain ⟨i, h₁, h₂⟩ := (w313712.and w579418).exists
    rw [← hg, ← map_one Z.ι, ← map_add, h, map_zero, h₂] at h₁
    have : (0 : ℚ) ≤ u i := Nat.cast_nonneg _
    linarith
  have w410702 : ∀ f : Φ, j f ≠ 0 := fun f => (map_ne_zero j).2 (hΦ f f.2)
  obtain ⟨S, hS₁, hS⟩ : ∃ S : Finset Z.K, 1 + g ∈ S ∧ ∀ (f : Φ), ∀ k ∈ Finset.Icc (-(R : ℤ)) R, j f / g ^ k ∈ S :=
    ⟨insert (1 + g) ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun x : Φ × ℤ => j x.1 / g ^ x.2),
      Finset.mem_insert_self _ _, fun f k hk => Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩)⟩
  have w209012 : ∀ f : Φ, j f ∈ S := fun f => by simpa using hS f 0 (by simp)
  obtain ⟨e', w681963, short⟩ := w124169 free 𝒮 Z S (fun i => E i ∪ B i) (η + η / 2) (η / 2) (half_pos hη) (by
    filter_upwards [hE, hB', hH, 𝒮.tendsto.eventually_ge_atTop 0] with i h₁ h₂ h₃ h₄
    have h₅ := Finset.sum_union_inter (s₁ := E i) (s₂ := B i) (f := fun q : Nat.Primes => Real.log (q : ℕ))
    have h₆ : 0 ≤ ∑ q ∈ E i ∩ B i, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h₇ : ∑ q ∈ B i, Real.log (q : ℕ) ≤ η / 2 * 𝒮.J i :=
      le_of_mul_le_mul_left (by nlinarith [h₂.2.1, mul_le_mul_of_nonneg_right w362179 h₄]) w221876
    linarith)
  obtain ⟨e, σ, he, hσ⟩ := w520211 ext Y Z j hj e' w681963
  obtain ⟨M, hM⟩ : ∃ M : Z.K → Fin Z.s → 𝒮.𝔸.L, ∀ f, M f = e' *ᵥ Z.w628129 Z.D f := ⟨_, fun _ => rfl⟩
  simp only [← hM] at short hσ
  have split : ∀ (f : Φ) (k : ℤ) b, M (j f / g ^ k) b = M (j f) b + -(((k : ℚ) : 𝒮.𝔸.L) * ((1 + y) * y⁻¹ * M (1 + g) b)) := by
    intro f k b
    have h : Z.w628129 Z.D (j f / g ^ k) =
        Z.w628129 Z.D (j f) - (((k : ℚ) : 𝒮.𝔸.L) * ((1 + y) * y⁻¹)) • Z.w628129 Z.D (1 + g) := by
      funext a
      rw [Pi.sub_apply, Pi.smul_apply, w156643.w628129, w156643.w628129, w156643.w628129, w237267 _ (w410702 f) hg0,
        w896831 _ hg0 hg1, map_sub, map_mul, map_mul, map_div₀ Z.ι (1 + g), map_add Z.ι, map_one, hg,
        map_intCast, Rat.cast_intCast, smul_eq_mul]
      ring
    rw [hM, hM, hM, h, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have w479701 : ∀ᶠ i in 𝒮.U, ∀ f : Φ, ∀ k ∈ Finset.Icc (-(R : ℤ)) R,
      𝒮.𝔸.val i (Z.ι (j f / g ^ k)) = 𝒮.𝔸.val i (Y.ι f) / (u i : ℚ) ^ k ∧ ∀ b, 𝒮.𝔸.val i (M (j f / g ^ k) b) =
        𝒮.𝔸.val i (M (j f) b) - k * ((1 + (u i : ℚ)) / u i * 𝒮.𝔸.val i (M (1 + g) b)) := by
    refine eventually_all.2 fun f => (eventually_all_finset _).2 fun k _ => .and ?_ (eventually_all.2 fun b => ?_)
    · filter_upwards [𝒮.𝔸.val_mul (Y.ι f) (y ^ k)⁻¹, hinv (y ^ k), w553462 values 𝒮.𝔸 y k, hy]
        with i h₁ h₂ h₃ h₄
      rw [map_div₀, map_zpow₀, hj, hg, div_eq_mul_inv, h₁, h₂, h₃, h₄, div_eq_mul_inv]
    · filter_upwards [𝒮.𝔸.val_add (M (j f) b) (-(((k : ℚ) : 𝒮.𝔸.L) * ((1 + y) * y⁻¹ * M (1 + g) b))),
        hneg (((k : ℚ) : 𝒮.𝔸.L) * ((1 + y) * y⁻¹ * M (1 + g) b)),
        𝒮.𝔸.val_mul ((k : ℚ) : 𝒮.𝔸.L) ((1 + y) * y⁻¹ * M (1 + g) b), 𝒮.𝔸.val_mul ((1 + y) * y⁻¹) (M (1 + g) b),
        𝒮.𝔸.val_mul (1 + y) y⁻¹, hinv y, hq k, w313712, hy] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
      rw [split, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, Rat.cast_id]
      ring
  refine ⟨e, he, ?_⟩
  filter_upwards [short, w479701, hB', w313712] with i h₁ h₂ h₃ h₄
  simp only [hσ]
  refine w948611 (B := B i) (R := R) (u := u i) (m₁ := fun a => 𝒮.𝔸.val i (M (1 + g) (σ a))) (fun f a => ?_)
    (fun q h f a => (h₁ _ _ (w209012 f) (w410702 f)).2 q (.inl (Finset.mem_union.2 h))) (fun q f k hk h a => ?_)
    (fun q h a => (h₁ _ _ hS₁ hg1).2 q (.inr ?_)) h₃.2.2
  · exact (h₁ _ _ (w209012 f) (w410702 f)).1.trans_eq (congrArg Real.exp (by ring))
  · have hk' := Finset.mem_Icc.2 (abs_le.1 hk)
    rw [← (h₂ f k hk').2]
    exact (h₁ _ _ (hS f k hk') (div_ne_zero (w410702 f) (zpow_ne_zero _ hg0))).2 q (.inr (by rw [(h₂ f k hk').1, h]))
  · rw [map_add, map_one, hg, h₄, h]

end w439130.V.w564828.v879065
