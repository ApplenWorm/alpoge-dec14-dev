module
public import P.M71067
import P.M06849

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module

private lemma w851604 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma w982173 {L L' : Type} [Field L] [NumberField L] [Field L']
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

private lemma w533933 {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight ![(1 : K), x * y] ≤ logHeight ![(1 : K), x] + logHeight ![(1 : K), y] := by
  simp only [w851604]
  exact logHeight₁_mul_le x y

private lemma w752197 {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    logHeight ![(1 : K), x ^ m] = m * logHeight ![(1 : K), x] := by
  simp only [w851604]
  exact logHeight₁_pow x m

private lemma w754920 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x⁻¹] = logHeight ![(1 : K), x] := by
  simp only [w851604]
  exact logHeight₁_inv x

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma w799126 (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self m

private lemma w323155 [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma w415422 (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (w799126 v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma w156787 {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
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

private lemma w386316 {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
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

private lemma w862333 {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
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

private lemma w002027 {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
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

private lemma w881930 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [NumberField K] (x : σ → K),
      logHeight ![(1 : K), aeval x P] ≤
        finrank ℚ K * B + P.totalDegree * ∑ i, logHeight ![(1 : K), x i] := by
  classical
  set A : ℝ := ∑ d ∈ P.support, |(P.coeff d : ℝ)| with hA
  have w671926 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 1 + A with hB
  have hB1 : 1 ≤ B := by linarith
  refine ⟨Real.log B, Real.log_nonneg hB1, fun K _ _ x => ?_⟩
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

private lemma w398225 {K : Type} [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K} (hx : IsIntegral ℤ x) :
    w.valuation K x ≤ 1 :=
  w.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

private lemma w181577 {L L' : Type} [Field L] [NumberField L]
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

private lemma w441119 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private lemma w394996 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ (S.subtype Nat.Prime : Finset Nat.Primes), Real.log ((q : ℕ) : ℝ) =
      ∑ q ∈ S, Real.log (q : ℝ) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := fun q : ℕ => Real.log (q : ℝ)),
    Finset.filter_true_of_mem hS]

private lemma w889933 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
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

private lemma w946248 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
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

private lemma w821340 {h C X Y Z d a E Λ : ℝ} (hd : 0 < d) (w966046 : 0 ≤ X)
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

private lemma w421802 {ι : Type} [Fintype ι] {h : ι → ℝ} {d M : ℝ}
    (hb : ∀ i, h i / d ≤ M) : (∑ i, h i) / d ≤ Fintype.card ι * M := by
  rw [Finset.sum_div]
  calc ∑ i, h i / d ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card ι * M := by simp

theorem w101253 : w820500 := by
  intro w837767 w546811 w681643 w493054 w025041 𝒞 g d K C₀ a₀ α
  obtain ⟨c₀, w296332, hc₀, w837767⟩ := w837767 d
  obtain ⟨w059547, w030011⟩ := w546811 d 𝒞.θ
  obtain ⟨w440614, w950382⟩ := w546811 d 𝒞.Φ
  obtain ⟨w450218, hB⟩ := w681643 d g 𝒞.Φ
  obtain ⟨_, w147088⟩ := w493054 𝒞
  obtain ⟨w359147, hD⟩ := w025041 𝒞 d
  choose w628812 w149754 w739831 using fun f => w881930 (𝒞.W f)
  obtain ⟨E, w076856, w152082, w355375⟩ : ∃ E : ℝ, 0 ≤ E ∧ K + |w359147| ≤ E ∧ C₀ + 1 ≤ E :=
    ⟨|K| + |w359147| + |C₀| + 1, by positivity, by linarith [le_abs_self K, abs_nonneg C₀],
      by linarith [le_abs_self C₀, abs_nonneg K, abs_nonneg w359147]⟩
  have w341844 : ∀ j, (𝒞.wt j : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := fun j =>
    (Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have w118885 : (1 : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hN : ∀ f, ((𝒞.W f).totalDegree : ℝ) ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := fun f =>
    Finset.single_le_sum (f := fun f => ((𝒞.W f).totalDegree : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ f)
  have w595136 : 0 ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have w747409 : ∀ f, w628812 f ≤ ∑ f, w628812 f := fun f =>
    Finset.single_le_sum (f := w628812) (fun f _ => w149754 f) (Finset.mem_univ f)
  have w577581 : 0 ≤ ∑ f, w628812 f := Finset.sum_nonneg fun f _ => w149754 f
  obtain ⟨w566773, w056776, w022539⟩ : ∃ w566773 : ℝ, w566773 = |w296332| * (0 + 2 * E) ∧ 0 ≤ w566773 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (by linarith)⟩
  obtain ⟨w056596, w144644, w408911⟩ : ∃ w056596 : ℝ, w056596 = |w059547| * (Fintype.card 𝒞.θ * |C₀| + 2 * E) ∧ 0 ≤ w056596 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (by linarith))⟩
  obtain ⟨w686899, w222260, w266490⟩ : ∃ w686899 : ℝ, w686899 = (1 + ∑ j, (𝒞.wt j : ℝ)) * w056596 + |C₀| ∧ 0 ≤ w686899 :=
    ⟨_, rfl, add_nonneg (mul_nonneg (by linarith) w408911) (abs_nonneg _)⟩
  obtain ⟨w351293, w524708, w814089⟩ : ∃ w351293 : ℝ, w351293 = ∑ f, w628812 f +
      (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * w686899) ∧ 0 ≤ w351293 :=
    ⟨_, rfl, add_nonneg w577581 (mul_nonneg w595136 (mul_nonneg (Nat.cast_nonneg _) w266490))⟩
  obtain ⟨w779472, hCs, w656579⟩ : ∃ w779472 : ℝ, w779472 = |w440614| * (Fintype.card 𝒞.Φ * w351293 + 2 * E) ∧ 0 ≤ w779472 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) w814089)
      (by linarith))⟩
  obtain ⟨CA, hCA, w932360⟩ : ∃ CA : ℝ, CA = |w450218| * (Fintype.card 𝒞.Φ * (w779472 + w351293) + 2 * E) ∧
      0 ≤ CA :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg w656579 w814089)) (by linarith))⟩
  refine ⟨c₀, w566773 + w056596 + w686899 + w779472 + CA, hc₀, ?_⟩
  intro L L' _ _ _ _ _ t y D n S w926297 hvalid _ w167635 hSp _ w956764
  obtain ⟨w795580, hgen, hrel, -, w846707, ⟨f₀, hf₀⟩, hdisc⟩ := w926297
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, w256841 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at w167635 w956764 hdisc ⊢
  have w453616 : 1 ≤ Λ := by linarith
  have w437587 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have w244574 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) w795580
  have w718289 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w834145 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have w149994 := w441119 L
  have w607661 := w441119 L'
  have w974015 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg w359147]) w437587)
  have w695223 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right w355375 w437587
    nlinarith
  have w183884 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' w795580 t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold w256841
      field_simp
    have w539228 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have w681963 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg w718289.le w437587
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ w718289).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self w359147) P
    have w800264 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg w359147) P) w681963
    have w029086 := mul_le_mul_of_nonneg_right w152082 (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ w834145, w539228]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have w389670 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact w394996 S hSp
  have w154345 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have w019127 : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, w411643, -, w404654, w196146⟩ := w837767 L w244574 S'
  obtain ⟨θ', w805784, -, w702590, w538822⟩ := w837767 L' w795580 S'
  rw [w389670] at w196146 w538822
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs w846707) (congr_fun h a₀)
  obtain ⟨l, w308160, w980384, w632006, hlh⟩ := w030011 L w244574 (fun a => D.s * t a) hu S'
  rw [w389670] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using w980384 a
  set x := 𝒞.w346830 (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, w946248, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero w308160 hDs)))
  obtain ⟨σ, w732630, w992307, w566970, w845741⟩ := w950382 L' w795580 _ hWx S'
  rw [w389670] at w845741
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [w732630] using this
  obtain ⟨A, w666939, hAint, w318764⟩ := hB L' w795580 _ S' hω w992307 w566970
  rw [w389670] at w318764
  have w604852 : logHeight ![(1 : L), l] / finrank ℚ L ≤ w056596 * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ |C₀| * Λ := fun a => by
      rw [← w982173 (L' := L')]
      exact (w167635 (Sum.inl a)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) w437587)
    have hX := w421802 hb
    have h := w821340 w718289 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) w149994
      w019127 hlh (a := Fintype.card 𝒞.θ * |C₀|) (by linarith) w974015 w695223
    rw [w144644]
    exact h
  have w032092 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ w056596 * Λ := by
    rw [w982173]
    exact w604852
  have w005547 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ w686899 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.v668546 v * D.v779970 t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.w346830, w950109.v779970, Cone.v668546, mul_pow, mul_assoc]
    have hw : (𝒞.v668546 v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
      rcases v with a | j
      · simpa [Cone.v668546] using w118885
      · simpa [Cone.v668546] using w341844 j
    have h1 := w533933 (algebraMap L L' l ^ 𝒞.v668546 v) (D.v779970 t y v)
    rw [w752197] at h1
    have h2 := (div_le_iff₀ w834145).mp (w167635 v)
    have w459039 := mul_le_mul_of_nonneg_left ((div_le_iff₀ w834145).mp w032092)
      (Nat.cast_nonneg (𝒞.v668546 v))
    have w367924 := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg w408911 w437587) w834145.le)
    have w931733 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) w437587)
      w834145.le
    rw [e, div_le_iff₀ w834145, w222260]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ w351293 * Λ := fun f => by
    have h := w739831 f L' x
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (w686899 * Λ) * finrank ℚ L' := by
      have := w421802 (d := (finrank ℚ L' : ℝ)) w005547
      rwa [div_le_iff₀ w834145] at this
    have w979360 : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * (w686899 * Λ) * finrank ℚ L') :=
      mul_le_mul (hN f) hs (Finset.sum_nonneg fun v _ => logHeight_nonneg _) w595136
    have G2 : (finrank ℚ L' : ℝ) * w628812 f ≤ finrank ℚ L' * ((∑ f, w628812 f) * Λ) :=
      mul_le_mul_of_nonneg_left ((w747409 f).trans (le_mul_of_one_le_right w577581 w453616)) w834145.le
    rw [div_le_iff₀ w834145, w524708]
    linarith
  have w413779 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ w779472 * Λ := by
    have hX := w421802 hW
    have h := w821340 w834145 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) w607661
      w019127 w845741 (a := Fintype.card 𝒞.Φ * w351293) (by linarith) w183884 w695223
    rw [hCs]
    exact h
  have w034748 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (w779472 + w351293) * Λ := fun f => by
    have h1 := w533933 σ (aeval x (𝒞.W f))
    have h2 := w413779
    have h3 := hW f
    rw [div_le_iff₀ w834145] at h2 h3 ⊢
    linarith
  have w001722 : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := w421802 w034748
    have h := w821340 w834145 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) w607661
      w019127 (w318764 f) (a := Fintype.card 𝒞.Φ * (w779472 + w351293)) (by linarith) w183884 w695223
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ w566773 + w056596 + w686899 + w779472 + CA → c * Λ ≤ (w566773 + w056596 + w686899 + w779472 + CA) * Λ :=
    fun hc => mul_le_mul_of_nonneg_right hc w437587
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨w805784, w411643, mul_ne_zero w308160 hDs, inv_ne_zero w732630, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => w404654 _ (w154345 q hq)⟩, ⟨θ', rfl, fun q hq => w702590 _ (w154345 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← w666939, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => w398225 w ((hsS a).algebraMap), ?_⟩
    exact w181577 (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (w632006 _ (w154345 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact w398225 w ((w147088 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (w154345 q hq) w hw
  · intro w hw
    have w203990 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : w950109 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, w950109.omega, w950109.v779970, div_inv_eq_mul, mul_comm]
    simp only [w203990]
    exact ⟨fun f => w398225 w (w992307 f), w566970 _ (w154345 q hq) w hw⟩
  · have h := w821340 w834145 le_rfl w607661 w019127 (X := 0) (C := w296332) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ w296332 * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact w538822)
      (by simp) w183884 w695223
    rw [← w056776] at h
    exact h.trans (hle (by linarith))
  · have h := w821340 w718289 le_rfl w149994 w019127 (X := 0) (C := w296332) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ w296332 * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact w196146)
      (by simp) w974015 w695223
    rw [← w056776] at h
    exact h.trans (hle (by linarith))
  · show logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact w604852.trans (hle (by linarith))
  · exact fun v => (w005547 v).trans (hle (by linarith))
  · show logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [w754920]
    exact w413779.trans (hle (by linarith))
  · exact fun f => (w001722 f).trans (hle (by linarith))

end w439130.w611278
