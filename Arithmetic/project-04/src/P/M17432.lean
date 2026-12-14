module
public import P.M39336
public import P.M37198
public import P.M13279

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma w723774 {R : Type*} [CommRing R] {I : Ideal R} {l l' : ℕ}
    (hc : Nat.Coprime l l') (h : (l : R) ∈ I) (h' : (l' : R) ∈ I) : I = ⊤ := by
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom R)
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma w018581 {A B : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)]

private lemma w142852 {d : ℝ} (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

private lemma w534807 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal S) {l : ℕ} (hl : l.Prime) (hI : Nat.card (S ⧸ I) = l) (w513829 : I.comap f ≠ ⊤) :
    Nat.card (R ⧸ I.comap f) = l := by
  have hg : Function.Injective (Ideal.quotientMap I f le_rfl) := Ideal.quotientMap_injective
  have hd : Nat.card (R ⧸ I.comap f) ∣ l := by
    rw [← hI, Nat.card_congr (AddMonoidHom.ofInjective (f := (Ideal.quotientMap I f le_rfl).toAddMonoidHom) hg).toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  rcases (Nat.dvd_prime hl).1 hd with h1 | h1
  · exact absurd (Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 h1).1) w513829
  · exact h1

private lemma w113096 {F : Type*} [Field F] [Fintype F] (ω : F)
    (w911673 : 1 + ω ^ 6 = 0) (h4 : 1 + ω ^ 4 + ω ^ 8 = 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ∣ Fintype.card F - 1 := by
  have h12 : ω ^ 12 = 1 := by linear_combination (ω ^ 6 - 1) * w911673
  have w038838 : ω ≠ 0 := by
    rintro rfl
    norm_num at h12
  have hdvd : orderOf ω ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  have w727210 : ¬ orderOf ω ∣ 6 := fun h => h2 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination w911673 - e)
  have w520164 : ¬ orderOf ω ∣ 4 := fun h => h3 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination h4 - (ω ^ 4 + 2) * e)
  have w472461 : orderOf ω = 12 := by
    have hle : orderOf ω ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hn : orderOf ω <;> omega
  rw [← w472461]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one ω w038838)

private lemma w130772 (w282145 : w101740) {K K' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Algebra K K'] (z : K') (hz : IsPrimitiveRoot z 12)
    (w795580 : finrank ℚ K' ≤ 4 * finrank ℚ K)
    (hdisc : |(discr K' : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K)
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ w484341 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ w484341 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, w698702 q (x k) = 0 := by
  classical
  choose S hSp w970961 w961691 using fun k => w976154 (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have w337249 : ∀ l ∈ T, l.Prime := by
    intro l hl
    simp only [hT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with (rfl | rfl) | (((hl | hl) | hl) | hl)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hSp 0 l hl
    · exact hSp 1 l hl
    · exact hSp 2 l hl
    · exact hSp 3 l hl
  have w791868 : 2 ∈ T := by simp [hT]
  have w369358 : 3 ∈ T := by simp [hT]
  have w110546 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hdd' : finrank ℚ K ≤ finrank ℚ K' :=
    LinearMap.finrank_le_finrank_of_injective (f := (algebraMap K K').toRatAlgHom.toLinearMap)
      (algebraMap K K').injective
  have w603212 : (finrank ℚ K : ℝ) ≤ finrank ℚ K' := by exact_mod_cast hdd'
  have w463900 : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have w555678 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K' * (h + 9) := by
    have w417024 : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := w018581 (A := {2, 3}) (B := S 0 ∪ S 1 ∪ S 2 ∪ S 3) w463900
    have hu1 := w018581 (A := S 0 ∪ S 1 ∪ S 2) (B := S 3) w463900
    have hu2 := w018581 (A := S 0 ∪ S 1) (B := S 2) w463900
    have hu3 := w018581 (A := S 0) (B := S 1) w463900
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := w142852 w110546
    have hK' : 8 * (finrank ℚ K : ℝ) * (h + 9) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
    have h0 := w961691 0
    have h1 := w961691 1
    have h2 := w961691 2
    have h3 := w961691 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
  obtain ⟨l, hl, w180663, hlb, Q, w703124, w497336, w398051⟩ :=
    w282145 K' T (8 * finrank ℚ K' * (h + 9)) w337249 hS0 w555678
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : ∀ (L : Type) [Field L] [NumberField L],
      (((discr L).natAbs : ℕ) : ℝ) = |(discr L : ℝ)| := fun L _ _ => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have w065424 : (((discr K').natAbs : ℕ) : ℝ) ≤ (((discr K).natAbs : ℕ) : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    rw [hcast K', hcast K]; exact hdisc
  have hB := w709408 (finrank ℚ K) (discr K).natAbs (finrank ℚ K')
    (discr K').natAbs h Module.finrank_pos hD Module.finrank_pos w795580 w065424 hh
  rw [hcast K] at hB
  have w894817 : (l : ℝ) ≤ w484341 (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have w667311 : l ≠ 2 := fun e => w180663 (e ▸ w791868)
  have w491648 : l ≠ 3 := fun e => w180663 (e ▸ w369358)
  have w356582 : 5 ≤ l := by
    by_contra hlt
    have w126279 := hl.two_le
    interval_cases l
    · exact w667311 rfl
    · exact w491648 rfl
    · exact absurd hl (by norm_num)
  by_cases w159769 : l = p
  · left
    rw [← w159769]
    exact w894817
  right
  have w653489 : Q ≠ ⊤ := w703124.ne_top
  have w940895 : Nat.card (𝓞 K' ⧸ Q) = l := by
    rw [← w398051, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let : Field (𝓞 K' ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 K' ⧸ Q) := Nat.finite_of_card_ne_zero (w940895 ▸ hl.ne_zero)
  let : Fintype (𝓞 K' ⧸ Q) := Fintype.ofFinite _
  have w165002 : Fintype.card (𝓞 K' ⧸ Q) = l := by rw [← Nat.card_eq_fintype_card, w940895]
  have w713276 : ∀ n : ℕ, n.Prime → n ≠ l → (n : 𝓞 K' ⧸ Q) ≠ 0 := by
    intro n hn hnl e
    refine w653489 (w723774 ((Nat.coprime_primes hl hn).2 (Ne.symm hnl)) w497336 ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast])
  let ζ : 𝓞 K' := ⟨z, hz.isIntegral (by norm_num)⟩
  have hζ : IsPrimitiveRoot ζ 12 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K') K') hz
      RingOfIntegers.coe_injective
  have w727708 : (1 : 𝓞 K') + ζ ^ 6 = 0 := by
    have h2 : IsPrimitiveRoot (ζ ^ 6) 2 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)
    simpa [Finset.sum_range_succ, add_comm] using h2.geom_sum_eq_zero (by norm_num)
  have w033666 : (1 : 𝓞 K') + ζ ^ 4 + ζ ^ 8 = 0 := by
    have h3 : IsPrimitiveRoot (ζ ^ 4) 3 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 12)
    have := h3.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
    linear_combination this
  set ω : 𝓞 K' ⧸ Q := Ideal.Quotient.mk Q ζ with hω
  have w182488 : 1 + ω ^ 6 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) w727708
    simpa [hω] using this
  have w816711 : 1 + ω ^ 4 + ω ^ 8 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) w033666
    simpa [hω] using this
  have f2 : (2 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using w713276 2 Nat.prime_two (Ne.symm w667311)
  have w207706 : (3 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using w713276 3 Nat.prime_three (Ne.symm w491648)
  have h12 := w113096 ω w182488 w816711 f2 w207706
  rw [w165002] at h12
  have w225285 : l % 12 = 1 := by omega
  set f : 𝓞 K →+* 𝓞 K' := algebraMap (𝓞 K) (𝓞 K')
  have hlq : ((l : ℕ) : 𝓞 K) ∈ Q.comap f := by
    rw [Ideal.mem_comap, map_natCast]; exact w497336
  have w041218 : Q.comap f ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hlq
    exact hl.ne_zero (by exact_mod_cast hlq)
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q.comap f, Ideal.IsPrime.comap f, w041218⟩
  have w516914 : Ideal.absNorm q.asIdeal = l := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact w534807 f Q hl w940895 (Ideal.IsPrime.comap f).ne_top
  refine ⟨l, q, hl, w356582, w159769, w225285, w894817, w516914, fun k => ?_⟩
  by_contra hk
  obtain ⟨l', w091444, w145834⟩ := w970961 k q hk
  have w356522 := hsub k w091444
  have w648241 : ((l' : ℕ) : 𝓞 K') ∈ Q := by
    have := Ideal.mem_comap.1 w145834
    rwa [map_natCast] at this
  exact w653489 (w723774
    ((Nat.coprime_primes hl (w337249 l' w356522)).2 (fun e => w180663 (e ▸ w356522))) w497336 w648241)

theorem w534919 (w282145 : w101740) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K)
    (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456)
    (p : ℕ) :
    (p : ℝ) ≤ w484341 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ w484341 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, w698702 q (x k) = 0 :=
  w130772 w282145 (IsCyclotomicExtension.zeta 12 K (CyclotomicField 12 K))
    (IsCyclotomicExtension.zeta_spec 12 K _) w539111.1
    w539111.2 x hx h hh hsum p

end w387988
