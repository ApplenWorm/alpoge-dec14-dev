module
public import P.M71067
import P.M06849

@[expose] public section

noncomputable section

namespace w439130.w611278.w764299

open MvPolynomial NumberField Height Module

lemma w851604 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

lemma w982173 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L'), algebraMap L L' x] / finrank ℚ L' =
      logHeight ![(1 : L), x] / finrank ℚ L := by
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have w573381 : algebraMap L L' ∘ ![(1 : L), x] = ![(1 : L'), algebraMap L L' x] := by
    funext i
    fin_cases i <;> simp
  have h := w439130.w056416.w469177 (L' := L') ![(1 : L), x]
  rw [w573381] at h
  have w718289 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have he : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  rw [h, ← Module.finrank_mul_finrank ℚ L L']
  push_cast
  field_simp

lemma w533933 {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight ![(1 : K), x * y] ≤ logHeight ![(1 : K), x] + logHeight ![(1 : K), y] := by
  simp only [w851604]
  exact logHeight₁_mul_le x y

lemma w752197 {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    logHeight ![(1 : K), x ^ m] = m * logHeight ![(1 : K), x] := by
  simp only [w851604]
  exact logHeight₁_pow x m

lemma w754920 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x⁻¹] = logHeight ![(1 : K), x] := by
  simp only [w851604]
  exact logHeight₁_inv x

section Local

variable {K : Type*} [Field K] {σ : Type*}

lemma w799126 (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self m

lemma w323155 [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

lemma w415422 (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (w799126 v _) (h d hd) (v.nonneg _) (abs_nonneg _)

lemma w156787 {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine w573381.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    w573381.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section w854257

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

lemma w386316 {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

lemma w862333 {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (w075085 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have w409063 := w386316 hx
  have w146112 := w386316 hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v w573381 => Real.iSup_le (w075085 v w573381) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow w409063]
    exact finprod_le_finprod₀ w146112 (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (w409063.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end w854257

lemma w002027 {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
    (x : σ → K) :
    logHeight (fun o : Option σ => o.elim 1 x) ≤ ∑ i, logHeight ![(1 : K), x i] := by
  classical
  let f : Option σ → σ → Fin 2 := fun o a => o.elim 0 fun i => if a = i then 1 else 0
  have hY : (fun o : Option σ => o.elim 1 x) =
      (fun I : σ → Fin 2 => ∏ a, ![(1 : K), x a] (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hY]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  exact logHeight_fun_prod_eq (x := fun a => ![(1 : K), x a]) fun a h => by
    simpa using congr_fun h 0

lemma w134479 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) (K : Type)
    [Field K] [NumberField K] (x : σ → K) :
    logHeight ![(1 : K), aeval x P] ≤
      finrank ℚ K * Real.log (1 + ∑ d ∈ P.support, |(P.coeff d : ℝ)|) +
        P.totalDegree * ∑ i, logHeight ![(1 : K), x i] := by
  classical
  set A : ℝ := ∑ d ∈ P.support, |(P.coeff d : ℝ)| with hA
  have w671926 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 1 + A with hB
  have hB1 : 1 ≤ B := by linarith
  set X : Option σ → K := fun o => o.elim 1 x with hX
  have w966046 : X ≠ 0 := fun h => one_ne_zero (congr_fun h none)
  set N := P.totalDegree
  have hM : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (X o) := fun v =>
    le_trans (by simp [X]) (Finite.le_ciSup (fun o => v (X o)) none)
  have hmono : ∀ v : AbsoluteValue K ℝ, ∀ d ∈ P.support,
      v (∏ i ∈ d.support, x i ^ d i) ≤ (⨆ o, v (X o)) ^ N := by
    intro v d hd
    have hM1 := hM v
    have hρ : ∀ i, v (x i) ≤ ⨆ o, v (X o) := fun i =>
      Finite.le_ciSup (fun o => v (X o)) (some i)
    refine (w323155 v hρ d).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hM1 ?_
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have w075085 : ∀ v ∈ AdmissibleAbsValues.archAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ B * (⨆ o, v (X o)) ^ N := by
    intro v _ j
    have hM1 := hM v
    have w462571 : 1 ≤ (⨆ o, v (X o)) ^ N := one_le_pow₀ hM1
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (w415422 v P x (hmono v)).trans ?_
      gcongr
      linarith
  have hnon : ∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ (⨆ o, v (X o)) ^ N := by
    intro v w573381 j
    have hM1 := hM v
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      exact one_le_pow₀ hM1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact w156787 (AdmissibleAbsValues.isNonarchimedean v w573381) P x
        (pow_nonneg (zero_le_one.trans hM1) _) (hmono v)
  have h := w862333 w966046 ![(1 : K), aeval x P] N hB1 w075085 hnon
  rw [totalWeight_eq_finrank] at h
  have hl : logHeight ![(1 : K), aeval x P] ≤ finrank ℚ K * Real.log B + N * logHeight X := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
    calc _ ≤ Real.log (B ^ finrank ℚ K * mulHeight X ^ N) := Real.log_le_log (mulHeight_pos _) h
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hX' := w002027 x
  exact hl.trans (by gcongr)

lemma w398225 {K : Type} [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K} (hx : IsIntegral ℤ x) :
    w.valuation K x ≤ 1 :=
  w.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

lemma w181577 {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {ι : Type} {q : ℕ} (hq : q.Prime) (u : ι → L)
    (hint : ∀ a, IsIntegral ℤ (u a))
    (hprim : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
      ∃ a, w.valuation L (u a) = 1)
    (w' : IsDedekindDomain.HeightOneSpectrum (𝓞 L')) (hw' : (q : 𝓞 L') ∈ w'.asIdeal) :
    ∃ a, w'.valuation L' (algebraMap L L' (u a)) = 1 := by
  let φ : 𝓞 L →+* 𝓞 L' := algebraMap (𝓞 L) (𝓞 L')
  have hcoe : ∀ r : 𝓞 L, algebraMap (𝓞 L') L' (φ r) = algebraMap L L' (algebraMap (𝓞 L) L r) :=
    fun r => rfl
  have w190203 : (q : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmem : (q : 𝓞 L) ∈ w'.asIdeal.comap φ := by
    rw [Ideal.mem_comap, map_natCast]
    exact hw'
  have := w'.isPrime
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.comap φ, inferInstance, fun h => w190203 (by rw [h] at hmem; simpa using hmem)⟩
  obtain ⟨a, ha⟩ := hprim w hmem
  refine ⟨a, ?_⟩
  let r : 𝓞 L := ⟨u a, (mem_integralClosure_iff ℤ L).mpr (hint a)⟩
  have hr : u a = algebraMap (𝓞 L) L r := rfl
  rw [hr, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem] at ha
  rw [hr, ← hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact ha

lemma w238895 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

lemma w394996 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ (S.subtype Nat.Prime : Finset Nat.Primes), Real.log ((q : ℕ) : ℝ) =
      ∑ q ∈ S, Real.log (q : ℝ) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := fun q : ℕ => Real.log (q : ℝ)),
    Finset.filter_true_of_mem hS]

lemma w889933 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {w : σ → ℕ} {n : ℕ} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w n) (c : A)
    (x : σ → A) : aeval (fun i => c ^ w i * x i) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = n := hφ (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  have he : ∑ i ∈ d.support, w i * d i = ∑ i ∈ d.support, d i • w i :=
    Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.mul_comm]
  rw [he]
  ring

lemma w946248 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.w346830 s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.w071940 t y) (𝒞.W f) := by
  have h : 𝒞.w346830 s t y =
      fun v => algebraMap L L' s ^ 𝒞.v668546 v * 𝒞.w071940 t y v := by
    funext v
    rcases v with a | j
    · simp [Cone.w346830, Cone.w071940, Cone.v668546, map_mul]
    · simp [Cone.w346830, Cone.w071940, Cone.v668546]
  rw [h]
  exact w889933 (𝒞.w945878 f) _ _

lemma w821340 {h C X Y Z d a E Λ : ℝ} (hd : 0 < d) (w966046 : 0 ≤ X)
    (w597482 : 0 ≤ Y) (w019127 : 0 ≤ Z) (hh : h ≤ C * (X + Y + d * Z)) (hX : X / d ≤ a * Λ)
    (hY : Y / d ≤ E * Λ) (w512847 : Z ≤ E * Λ) : h / d ≤ |C| * (a + 2 * E) * Λ := by
  have h1 : h ≤ |C| * (X + Y + d * Z) :=
    hh.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have e : X + Y + d * Z = d * (X / d + Y / d + Z) := by field_simp
  rw [e] at h1
  have h2 : h / d ≤ |C| * (X / d + Y / d + Z) := by
    rw [div_le_iff₀ hd]
    linarith
  calc h / d ≤ |C| * (X / d + Y / d + Z) := h2
    _ ≤ |C| * (a * Λ + E * Λ + E * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = |C| * (a + 2 * E) * Λ := by ring

lemma w421802 {ι : Type} [Fintype ι] {h : ι → ℝ} {d M : ℝ}
    (hb : ∀ i, h i / d ≤ M) : (∑ i, h i) / d ≤ Fintype.card ι * M := by
  rw [Finset.sum_div]
  calc ∑ i, h i / d ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card ι * M := by simp

lemma w894566 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ)
    {n : ℕ} (hP : P.totalDegree ≤ n) : P.support.card ≤ (n + 1) ^ Fintype.card σ := by
  classical
  have h := Finset.card_le_card_of_injOn (s := P.support)
    (t := Fintype.piFinset fun _ : σ => Finset.range (n + 1))
    (fun μ : σ →₀ ℕ => (μ : σ → ℕ)) (fun μ hμ => ?_)
    (fun μ _ ν _ h => DFunLike.coe_injective h)
  · rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at h
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine ((Finsupp.le_degree i μ).trans ?_).trans hP
    exact le_of_eq_of_le rfl (le_totalDegree hμ)

lemma w853809 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) (N : ℕ)
    (w795580 : P.totalDegree ≤ N) (hc : ∀ m, |P.coeff m| ≤ N) (hσ : Fintype.card σ ≤ 2 * N) :
    Real.log (1 + ∑ d ∈ P.support, |(P.coeff d : ℝ)|) ≤ ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) := by
  have w671926 : 0 ≤ ∑ d ∈ P.support, |(P.coeff d : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ∑ d ∈ P.support, |(P.coeff d : ℝ)| by
    linarith)
  have hc' : ∀ d ∈ P.support, |(P.coeff d : ℝ)| ≤ N := fun d _ => by
    rw [← Int.cast_abs]
    exact_mod_cast hc d
  have h2 := Finset.sum_le_card_nsmul _ _ _ hc'
  rw [nsmul_eq_mul] at h2
  have h3 : (P.support.card : ℝ) ≤ ((N : ℝ) + 1) ^ (2 * N) := by
    have h := w894566 P w795580
    have h' : (N + 1) ^ Fintype.card σ ≤ (N + 1) ^ (2 * N) :=
      Nat.pow_le_pow_right (Nat.succ_pos N) hσ
    exact_mod_cast h.trans h'
  have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) N)
  push_cast
  linarith

end w439130.w611278.w764299
