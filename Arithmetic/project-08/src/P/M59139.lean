module
public import P.M59607

@[expose] public section

namespace w387988

open PowerSeries

private theorem w213790 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    w385320 D b = ∑ k, MvPolynomial.monomial
      (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) (b k) := by
  unfold w385320
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private theorem w436403 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) :
    (w385320 D b).coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) = b k := by
  rw [w213790, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
  · simp [MvPolynomial.coeff_monomial]
  · intro k' _ hk'
    rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun h => ?_
    exfalso
    apply hk'
    have h0 : (k'.1 : ℕ) = k.1 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 : (k'.2 : ℕ) = k.2 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem w753744 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (w385320 D b).support) (i : Fin 2) : m i ≤ D := by
  classical
  rw [w213790] at hm
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hk' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hk)
  subst hk'
  have h1 := k.1.is_lt
  have h2 := k.2.is_lt
  fin_cases i <;> simp <;> omega

private theorem w781038 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (i : Fin 2) : (w385320 D b).degreeOf i ≤ D :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm => w753744 D b hm i

private theorem w844835 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (w385320 D b).totalDegree ≤ 2 * D := by
  unfold w385320
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  have h3 := k.1.is_lt
  have h4 := k.2.is_lt
  omega

private theorem w490467 {D : ℕ} {b : Fin (D + 1) × Fin (D + 1) → ℚ} (hb : b ≠ 0) :
    w385320 D b ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
  intro h
  apply hk
  rw [← w436403 D b k, h]
  simp

private theorem w614253 {D : ℕ} {H : MvPolynomial (Fin 2) ℚ}
    (hH : ∀ i, H.degreeOf i ≤ D) : ∃ b, H = w385320 D b := by
  refine ⟨fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)), ?_⟩
  ext m
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i
    fin_cases i <;> simp
  by_cases h : m 0 ≤ D ∧ m 1 ≤ D
  · have := w436403 D
      (fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)))
      (⟨m 0, by omega⟩, ⟨m 1, by omega⟩)
    rw [hm]
    exact this.symm
  · have h1 : m ∉ H.support := fun hs => h ⟨(MvPolynomial.monomial_le_degreeOf 0 hs).trans (hH 0),
      (MvPolynomial.monomial_le_degreeOf 1 hs).trans (hH 1)⟩
    have h2 : m ∉ (w385320 D fun k =>
        H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ))).support := fun hs =>
      h ⟨w753744 D _ hs 0, w753744 D _ hs 1⟩
    rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

private theorem w296030 {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) : (f * g).degreeOf 0 = f.degreeOf 0 + g.degreeOf 0 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv, ← MvPolynomial.natDegree_finSuccEquiv,
    ← MvPolynomial.natDegree_finSuccEquiv, map_mul, Polynomial.natDegree_mul]
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hf
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hg

private theorem w055100 {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (i : Fin 2) :
    (f * g).degreeOf i = f.degreeOf i + g.degreeOf i := by
  fin_cases i
  · exact w296030 hf hg
  · have hr : ∀ q : MvPolynomial (Fin 2) K,
        q.degreeOf 1 = (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q).degreeOf 0 := by
      intro q
      have := MvPolynomial.degreeOf_rename_of_injective (p := q)
        (Equiv.swap (0 : Fin 2) 1).injective 1
      rw [Equiv.swap_apply_right] at this
      exact this.symm
    have hinj := MvPolynomial.rename_injective (R := K) _ (Equiv.swap (0 : Fin 2) 1).injective
    simp only [Fin.mk_one, Fin.isValue]
    rw [hr, hr f, hr g, map_mul]
    exact w296030 ((map_ne_zero_iff _ hinj).mpr hf) ((map_ne_zero_iff _ hinj).mpr hg)

private theorem w992408 {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hfg : f ∣ g) (hg : g ≠ 0) (i : Fin 2) : f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨t, rfl⟩ := hfg
  rw [w055100 (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

private theorem w075406 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial.map f q).degreeOf i ≤ q.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem w889084 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) : (MvPolynomial.map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem w486926 {K : Type} [Field K] {q : MvPolynomial (Fin 2) K}
    (hq : Irreducible q) : 0 < q.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  apply hq.not_isUnit
  rw [h0]
  have hc : q.coeff 0 ≠ 0 := by
    intro hc
    rw [hc, map_zero] at h0
    exact hq.ne_zero h0
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private theorem w152768 {K : Type} [Field K] (B : MvPolynomial (Fin 2) K) :
    ∀ F : MvPolynomial (Fin 2) K, F ≠ 0 →
      ∃ G H : MvPolynomial (Fin 2) K, ∃ n : ℕ, F = G * H ∧ G ∣ B ^ n ∧ IsRelPrime H B := by
  intro F
  induction hN : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ N ih =>
  intro hF
  by_cases hrel : IsRelPrime F B
  · exact ⟨1, F, 0, (one_mul F).symm, by simp, hrel⟩
  · obtain ⟨d, w418463, w600512, hdu⟩ : ∃ d, d ∣ F ∧ d ∣ B ∧ ¬ IsUnit d := by
      by_contra w713276
      apply hrel
      intro d w418463 w600512
      by_contra hdu
      exact w713276 ⟨d, w418463, w600512, hdu⟩
    have w579870 : d ≠ 0 := by
      rintro rfl
      exact hF (zero_dvd_iff.mp w418463)
    obtain ⟨q, hq, w146431⟩ := WfDvdMonoid.exists_irreducible_factor hdu w579870
    obtain ⟨F', rfl⟩ := w146431.trans w418463
    have hF' : F' ≠ 0 := right_ne_zero_of_mul hF
    have w795580 := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hF'
    have hpos := w486926 hq
    obtain ⟨G, H, n, hGH, w297803, w252779⟩ := ih F'.totalDegree (by omega) F' rfl hF'
    refine ⟨q * G, H, n + 1, by rw [hGH, mul_assoc], ?_, w252779⟩
    rw [pow_succ']
    exact mul_dvd_mul (w146431.trans w600512) w297803

private theorem w362809 {K : Type} [Field K] {g h : K⟦X⟧} {M N c : ℕ}
    (hgh : (X : K⟦X⟧) ^ M ∣ g * h) (hg : g ≠ 0) (hc : order g ≤ c) (hNM : N + c ≤ M) :
    (X : K⟦X⟧) ^ N ∣ h := by
  by_cases hh : h = 0
  · rw [hh]
    exact dvd_zero _
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  apply coeff_of_lt_order
  have h1 : (M : ℕ∞) ≤ order (g * h) := nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hgh)
  rw [order_mul] at h1
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hg)
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hh)
  rw [← ha, ← he] at h1
  rw [← ha] at hc
  rw [← he]
  have h2 : M ≤ a + e := by exact_mod_cast h1
  have h3 : a ≤ c := by exact_mod_cast hc
  exact_mod_cast (by omega : m < e)

private theorem w447289 {K : Type} [Field K] {v : Fin 2 → K⟦X⟧}
    (w573381 : ∀ (A : MvPolynomial (Fin 2) K) (δ : ℕ), Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
      (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval v A → MvPolynomial.aeval v A = 0)
    {B' : MvPolynomial (Fin 2) K} (hB' : B' ≠ 0) {δ₀ : ℕ} (hδ₀ : ∀ i, B'.degreeOf i ≤ δ₀) (n : ℕ) :
    ∀ R : MvPolynomial (Fin 2) K, R ∣ B' ^ n → MvPolynomial.aeval v R ≠ 0 →
      order (MvPolynomial.aeval v R) ≤ (60 * δ₀ * R.totalDegree : ℕ) := by
  intro R
  induction hN : R.totalDegree using Nat.strong_induction_on generalizing R with
  | _ N ih =>
  intro w544230 hR
  have w221876 : R ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  by_cases hu : IsUnit R
  · have hcu := PowerSeries.isUnit_iff_constantCoeff.mp (hu.map (MvPolynomial.aeval v))
    have h0 : order (MvPolynomial.aeval v R) = 0 := by
      by_contra w713276
      exact hcu.ne_zero (order_ne_zero_iff_constCoeff_eq_zero.mp w713276)
    rw [h0]
    exact bot_le
  · obtain ⟨q, hq, s, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu w221876
    have hs0 : s ≠ 0 := right_ne_zero_of_mul w221876
    rw [map_mul] at hR ⊢
    have w127245 : MvPolynomial.aeval v q ≠ 0 := left_ne_zero_of_mul hR
    have w491466 : MvPolynomial.aeval v s ≠ 0 := right_ne_zero_of_mul hR
    have w795580 := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hs0
    have hpos := w486926 hq
    have w713750 : q ∣ B' :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_of_dvd_pow
        (dvd_of_mul_right_dvd w544230)
    have w577688 : ∀ i, q.degreeOf i ≤ δ₀ := fun i => (w992408 w713750 hB' i).trans (hδ₀ i)
    have hδ : ∀ i, q.degreeOf i ≤ max (q.degreeOf 0) (q.degreeOf 1) := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have w333358 : max (q.degreeOf 0) (q.degreeOf 1) ≤ δ₀ := max_le (w577688 0) (w577688 1)
    have w523957 : max (q.degreeOf 0) (q.degreeOf 1) ≤ q.totalDegree :=
      max_le (MvPolynomial.degreeOf_le_totalDegree q 0) (MvPolynomial.degreeOf_le_totalDegree q 1)
    have w504820 : order (MvPolynomial.aeval v q) ≤
        (60 * max (q.degreeOf 0) (q.degreeOf 1) ^ 2 : ℕ) := by
      by_contra hlt
      rw [not_le] at hlt
      apply w127245
      apply w573381 q _ hq hδ
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      apply coeff_of_lt_order
      exact lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp hm) hlt
    have w496906 := ih s.totalDegree (by omega) s rfl (dvd_of_mul_left_dvd w544230) w491466
    rw [order_mul]
    refine (add_le_add w504820 w496906).trans ?_
    rw [← Nat.cast_add, Nat.cast_le, ← hN, w795580]
    have hsq : max (q.degreeOf 0) (q.degreeOf 1) ^ 2 ≤ δ₀ * q.totalDegree := by
      rw [sq]
      exact Nat.mul_le_mul w333358 w523957
    nlinarith

private theorem w505465 {K : Type} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    {j₀ : ℤ} {u : K} (h : w057407 p j₀ u) : u ≠ 0 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rintro rfl
  obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := h
  · have h1 : ((a : K) + b * θ) ^ 4 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b * θ) * h2 + (b : K) ^ 2 * hθ
  · have h1 : ((a : K) + b * θ) ^ 6 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 - a * b + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b - b * θ) * h2 + (b : K) ^ 2 * hθ

private theorem w830640 {E L : Type} [Field E] [CharZero E] [Field L] [CharZero L]
    (ι : E →+* L) (v : Fin 2 → E⟦X⟧) (Q : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.map ι (MvPolynomial.aeval v Q) =
      MvPolynomial.aeval (fun i => PowerSeries.map ι (v i)) Q := by
  have h : (PowerSeries.map ι).comp (algebraMap ℚ E⟦X⟧) = algebraMap ℚ L⟦X⟧ := Subsingleton.elim _ _
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact RingHom.congr_fun h q
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private theorem w923845 {E L : Type} [Field E] [Field L] (ι : E →+* L) (j₀ : ℤ) (φ : E⟦X⟧) :
    (fun i => PowerSeries.map ι (![C (j₀ : E) + X, C (j₀ : E) + φ] i)) =
      ![C (j₀ : L) + X, C (j₀ : L) + PowerSeries.map ι φ] := by
  funext i
  fin_cases i <;> simp

private theorem w651780 (w639332 : w328202) (w385866 : w616529)
    {p : ℕ} (hp : p.Prime) (w729210 : 5 ≤ p) {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728)
    {E : Type} [Field E] [CharZero E] (w : E) (hw : w ≠ 0) (w462661 : E →+* ℂ)
    (w171211 : w057407 p j₀ (w462661 w))
    {K : Type} [Field K] [CharZero K] (w112161 : E →+* K) {φ : K⟦X⟧} (w691869 : w650034 (j₀ : K) (w112161 w) φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  obtain ⟨P, -, hP⟩ := w639332 j₀ hj
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E⟦X⟧, ∀ n, coeff n ψ =
      Polynomial.aeval w (P n) / ((6 * (3 * n + 1).factorial : ℕ) : E) ^ (100 * n) :=
    ⟨PowerSeries.mk _, fun n => coeff_mk _ _⟩
  have hcoe : ∀ (L : Type) [Field L] [CharZero L] (ι : E →+* L) (n : ℕ),
      coeff n (PowerSeries.map ι ψ) =
        Polynomial.aeval (ι w) (P n) / ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) := by
    intro L _ _ ι n
    rw [coeff_map, hψ, map_div₀, map_pow, map_natCast]
    congr 1
    exact (Polynomial.aeval_algHom_apply ι.toIntAlgHom w (P n)).symm
  have w713276 : ∀ (L : Type) [Field L] [CharZero L] (n : ℕ),
      ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) ≠ 0 :=
    fun L _ _ n => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))
  have w428092 : PowerSeries.map w112161 ψ = φ := by
    have hc := (hP K (w112161 w) φ ((map_ne_zero w112161).mpr hw)).mp w691869
    ext n
    rw [hcoe K w112161 n, div_eq_iff (w713276 K n), ← hc n, mul_comm]
  have w496378 : w650034 ((j₀ : ℤ) : ℂ) (w462661 w) (PowerSeries.map w462661 ψ) := by
    refine (hP ℂ (w462661 w) _ ((map_ne_zero w462661).mpr hw)).mpr fun n => ?_
    rw [hcoe ℂ w462661 n, mul_div_cancel₀ _ (w713276 ℂ n)]
  intro h0
  have hE : MvPolynomial.aeval ![C (j₀ : E) + X, C (j₀ : E) + ψ] Q = 0 := by
    apply PowerSeries.map_injective w112161 w112161.injective
    rw [map_zero, w830640, w923845, w428092, h0]
  have hC := congrArg (PowerSeries.map w462661) hE
  rw [w830640, w923845, map_zero] at hC
  have w894379 : MvPolynomial.map (algebraMap ℚ ℂ) Q ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne hQ
  apply w385866 p j₀ (w462661 w) (PowerSeries.map w462661 ψ) (MvPolynomial.map (algebraMap ℚ ℂ) Q) hp w729210 w171211
    w496378 w894379 ((w075406 _ Q 1).trans hQp)
  rw [MvPolynomial.aeval_map_algebraMap]
  exact hC

private theorem w641183 (w639332 : w328202) (w385866 : w616529)
    {p : ℕ} (hp : p.Prime) (w729210 : 5 ≤ p) {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {u : K}
    {φ : K⟦X⟧} (hm : w057407 p j₀ u) (w691869 : w650034 (j₀ : K) u φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  have hu := w505465 hp hm
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hua⟩ | ⟨rfl, hθ, hab, hua⟩⟩ := hm
  · have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg x]
    have : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    let w112161 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let w462661 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) Complex.I (by simp)
    let w : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 4 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 2
    have w368782 : w112161 w = u := by
      simp only [w, w112161, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← w368782, h, map_zero]
    refine w651780 w639332 w385866 hp w729210 (Or.inr rfl) w hw w462661 ?_ w112161
      (w368782 ▸ w691869) hQ hQp
    refine ⟨a, b, Complex.I, Or.inl ⟨rfl, by simp, hab, ?_⟩⟩
    simp only [w, w462661, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp
  · have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg (2 * x + 1)]
    have : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
      have h3 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
      refine ⟨Complex.exp (2 * Real.pi * Complex.I / 3), ?_⟩
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h3
      linear_combination h3
    let w112161 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let w462661 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) ω (by simpa using hω)
    let w : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 6 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 3
    have w368782 : w112161 w = u := by
      simp only [w, w112161, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← w368782, h, map_zero]
    refine w651780 w639332 w385866 hp w729210 (Or.inl rfl) w hw w462661 ?_ w112161
      (w368782 ▸ w691869) hQ hQp
    refine ⟨a, b, ω, Or.inr ⟨rfl, hω, hab, ?_⟩⟩
    simp only [w, w462661, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp

private def w725899 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem w488683 (k : ℕ) (hk : 5 ≤ k) : 2 * 10 ^ 8 ≤ w725899 k := by
  unfold w725899
  have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 2 * 10 ^ 8 ≤ 2 ^ 2 ^ 5 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private theorem w445095 {p : ℕ} (hp : w336002 ≤ p) : 2 * 10 ^ 8 ≤ p := by
  have h : w336002 = w725899 160 := rfl
  rw [h] at hp
  have := w488683 160 (by norm_num)
  omega

theorem w148299 : w123462 := by
  intro w639332 w385866 w098827 w286148 w841431 p B hp hpc hB w327331
  have w435719 := w445095 hpc
  obtain ⟨A, -, hA⟩ := w841431 w639332 w286148 p (2 * 10 ^ 8) (8 * 10 ^ 15) hp hpc (by norm_num)
    (by norm_num)
  obtain ⟨b, w055743, w203463⟩ : ∃ b : Fin (2 * 10 ^ 8 + 1) × Fin (2 * 10 ^ 8 + 1) → ℚ,
      b ≠ 0 ∧ Matrix.mulVec (A.map (Int.cast : ℤ → ℚ)) b = 0 := by
    have w441061 := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (A.map (Int.cast : ℤ → ℚ)).mulVecLin) (by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
        simp only [Fintype.card_prod, Fintype.card_fin]
        norm_num)
    obtain ⟨b, hb, w055743⟩ := (Submodule.ne_bot_iff _).mp w441061
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb
    exact ⟨b, w055743, hb⟩
  have hF0 := w490467 w055743
  have w971206 := (hA b).mp w203463
  obtain ⟨G, H, n, w846187, w297803, w252779⟩ :=
    w152768 B (w385320 (2 * 10 ^ 8) b) hF0
  have w736210 : G ≠ 0 := left_ne_zero_of_mul (w846187 ▸ hF0)
  have w927910 : G ∣ w385320 (2 * 10 ^ 8) b := ⟨H, w846187⟩
  have w368621 : H ∣ w385320 (2 * 10 ^ 8) b := ⟨G, by rw [w846187, mul_comm]⟩
  obtain ⟨b', hb'⟩ := w614253 fun i =>
    (w992408 w368621 hF0 i).trans (w781038 _ b i)
  refine ⟨b', ?_, hb' ▸ w252779⟩
  rw [← hb']
  intro K _ _ j₀ u φ hm w691869
  have w379302 := w971206 K j₀ u φ hm w691869
  rw [w846187, map_mul] at w379302
  have w268925 : G.degreeOf 1 ≤ p :=
    ((w992408 w927910 hF0 1).trans (w781038 _ b 1)).trans w435719
  have hGK := w641183 w639332 w385866 hp (by omega) hm w691869 w736210 w268925
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, ⟨h, -⟩ | ⟨h, -⟩⟩ := hm
    · exact Or.inr h
    · exact Or.inl h
  have hu := w505465 hp hm
  have hB' : MvPolynomial.map (algebraMap ℚ K) B ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ K).injective).ne hB
  have w735714 : MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ]
      (MvPolynomial.map (algebraMap ℚ K) G) ≠ 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hGK
  have w472461 := w447289 (fun A δ hA hδ => w098827 K j₀ u φ A δ hj hu w691869 hA hδ) hB'
    (δ₀ := 10 ^ 5) (fun i => ((w075406 _ B i).trans (w327331 i).le)) n
    (MvPolynomial.map (algebraMap ℚ K) G)
    (by rw [← map_pow]; exact map_dvd _ w297803) w735714
  rw [MvPolynomial.aeval_map_algebraMap] at w472461
  have w446516 : (MvPolynomial.map (algebraMap ℚ K) G).totalDegree ≤ 2 * (2 * 10 ^ 8) :=
    ((w889084 _ G).trans (MvPolynomial.totalDegree_le_of_dvd_of_isDomain w927910 hF0)).trans
      (w844835 _ b)
  refine w362809 w379302 hGK (w472461.trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ w446516))) ?_
  norm_num

end w387988
