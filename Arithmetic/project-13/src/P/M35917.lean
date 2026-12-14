import P.M99866

noncomputable section
namespace w439130.w000119
open Polynomial NumberField w439130.v896959

private def w553907 {K : Type} [Field K] (σ : K →+* ℂ) : AbsoluteValue K ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

private theorem w682569 {K : Type} [Field K] (abv : AbsoluteValue K ℝ) (f g : K[X])
    (m n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hf : ∀ k, abv (f.coeff k) ≤ x) (hg : ∀ k, abv (g.coeff k) ≤ x)
    (i j : Fin (m + n)) :
    abv (sylvester f g m n i j) ≤ x := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg, hx]

private theorem w174658 {K : Type} [Field K] [NumberField K] (α : K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ r) : house α ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun σ => h σ

private theorem w481262 (q : ℕ) (B' : ℝ) (hq : 1 ≤ q) (hB : 0 ≤ B') :
    ((q + (q - 1)).factorial : ℝ) * (q * Real.exp B') ^ (q + (q - 1)) ≤
      Real.exp (8 * q ^ 2 * (B' + 1)) := by
  set N := q + (q - 1)
  have hN2 : (N : ℝ) ≤ 2 * q := by
    have : N ≤ 2 * q := by omega
    exact_mod_cast this
  have w255358 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfac : (N.factorial : ℝ) ≤ (2 * q : ℝ) ^ N := by
    calc (N.factorial : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow N
      _ = (N : ℝ) ^ N := by push_cast; ring
      _ ≤ (2 * q : ℝ) ^ N := by gcongr
  have w969836 : (2 * q : ℝ) ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q : ℝ)]
  have hq' : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  calc ((N.factorial : ℕ) : ℝ) * (q * Real.exp B') ^ N
      ≤ (2 * q : ℝ) ^ N * (q * Real.exp B') ^ N := by gcongr
    _ = (2 * q * q * Real.exp B') ^ N := by rw [← mul_pow]; ring
    _ ≤ (Real.exp (2 * q) * Real.exp q * Real.exp B') ^ N := by gcongr
    _ = Real.exp (N * (3 * q + B')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (8 * q ^ 2 * (B' + 1)) := by
        apply Real.exp_le_exp.2
        have h3 : 0 ≤ 3 * (q : ℝ) + B' := by positivity
        calc (N : ℝ) * (3 * q + B') ≤ 2 * q * (3 * q + B') := by gcongr
          _ ≤ 8 * q ^ 2 * (B' + 1) := by
            nlinarith [mul_nonneg (mul_nonneg hB (by positivity : (0 : ℝ) ≤ q))
                (by linarith : (0 : ℝ) ≤ 4 * q - 1)]

theorem w278890 : w177925 := by
  intro F _ _ q f B' hq w795580 hsep hB w639332
  set φ := algebraMap (𝓞 F) F
  have hφ : Function.Injective φ := RingOfIntegers.coe_injective
  set w461042 := f.map φ with w369937
  have w921596 : w461042.natDegree = q := by rw [w369937, natDegree_map_eq_of_injective hφ, w795580]
  have w310489 : (derivative w461042).natDegree = q - 1 := by rw [natDegree_derivative, w921596]
  obtain ⟨u, w, -, -, w759487⟩ := exists_mul_add_mul_eq_C_resultant (m := q) (n := q - 1) f
      (derivative f)
    w795580.le ((natDegree_derivative_le f).trans (by rw [w795580])) (Or.inl (by omega))
  have w428092 : φ (resultant f (derivative f) q (q - 1)) =
      resultant w461042 (derivative w461042) q (q - 1) := by
    rw [w369937, derivative_map, resultant_map_map]
  refine ⟨resultant f (derivative f) q (q - 1), u, w, ?_, ?_, ?_⟩
  · intro h0
    have w713276 := resultant_ne_zero w461042 (derivative w461042) hsep
    rw [w921596, w310489, ← w428092, h0, map_zero] at w713276
    exact w713276 rfl
  · rw [← w759487]; ring
  ·
    have hc : ∀ k, house (φ (f.coeff k)) ≤ Real.exp B' := by
      intro k
      have h1 := w639332 k
      rw [w168457, Real.log_le_iff_le_exp (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    set x : ℝ := q * Real.exp B' with hx
    have w255358 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le w255358 (Real.one_le_exp hB)
    have hcf : ∀ k, house (w461042.coeff k) ≤ x := by
      intro k
      rw [w369937, coeff_map]
      calc house (φ (f.coeff k)) ≤ 1 * Real.exp B' := by rw [one_mul]; exact hc k
        _ ≤ x := mul_le_mul_of_nonneg_right w255358 (Real.exp_pos _).le
    have hcd : ∀ k, house ((derivative w461042).coeff k) ≤ x := by
      intro k
      rw [coeff_derivative]
      by_cases hk : k + 1 ≤ q
      · have hcast : ((k : F) + 1) = ((k + 1 : ℕ) : F) := by push_cast; ring
        rw [hcast, mul_comm, house_nat_mul]
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * house (w461042.coeff (k + 1)) ≤ q * Real.exp B' :=
              mul_le_mul hk' (by rw [w369937, coeff_map]; exact hc (k + 1)) (house_nonneg _)
                  (by positivity)
          _ = x := rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        simp only [house, map_zero, norm_zero]
        linarith
    have w115161 : house (φ (resultant f (derivative f) q (q - 1))) ≤
        ((q + (q - 1)).factorial : ℝ) * x ^ (q + (q - 1)) := by
      rw [w428092]
      refine w174658 _ (by positivity) fun σ => ?_
      have w557112 := Matrix.det_le (abv := w553907 σ)
          (A := sylvester w461042 (derivative w461042) q (q - 1)) (x := x)
        (w682569 _ _ _ _ _ (by positivity)
          (fun k => (norm_embedding_le_house _ σ).trans (hcf k))
          (fun k => (norm_embedding_le_house _ σ).trans (hcd k)))
      simpa [w553907, resultant, nsmul_eq_mul] using w557112
    have hpos : 0 < max 1 (house (φ (resultant f (derivative f) q (q - 1)))) := by positivity
    show Real.log (max 1 (house (φ _))) ≤ _
    rw [Real.log_le_iff_le_exp hpos]
    refine max_le ?_ ?_
    · exact Real.one_le_exp (by positivity)
    · exact w115161.trans (w481262 q B' hq hB)

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField w439130.v896959

namespace w096725
variable {F : Type} [Field F]

theorem w486902 (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((w009707 G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [w009707, eval_eq']
  simp [Fin.prod_univ_two]

theorem w144783 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm

theorem w797177 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := w144783 hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := w144783 hG hm
      have h2 := w144783 hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h

variable [NumberField F]

theorem w803720 {c : 𝓞 F} {B : ℝ} (h : w168457 c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [w168457, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h

theorem w664502 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, w168457 (G.coeff i) ≤ B) :
    house ((w009707 G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have w755455 : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have w167360 : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have w220495 : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← w096725.w144783 hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (w803720 (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) w755455 _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) w167360 _)
  rw [w486902]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ w220495) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast w797177 hG

theorem w064905 (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (w168457 x) (w168457 y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

end w096725

open w096725 in
theorem w235436 : w096725 := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have w619423 : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((w009707 G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le w619423 (w664502 x y hG hB)
  have w463900 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at w463900
  have w780477 : (q : ℝ) * Real.log M ≤ q * max (w168457 x) (w168457 y) :=
    mul_le_mul_of_nonneg_left (w064905 x y) (Nat.cast_nonneg q)
  have w573381 : w168457 (w009707 G x y) = Real.log (max 1 (house ((w009707 G x y : 𝓞 F) : F))) := rfl
  linarith
end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open NumberField Module IsDedekindDomain w439130.F

namespace w107227
variable {F : Type} [Field F] [NumberField F]

def v668546 (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)

theorem v508280 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ v668546 v := Real.log_natCast_nonneg _

theorem w526564 {y : 𝓞 F} (hy : y ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v w573381 =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 w573381)⟩

open Classical in
theorem w896254 {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    w538677 (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then v668546 v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), v668546 v =
      ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal),
          Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, w538677]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ =>
      Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩,
      Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩

open Classical in
theorem w964396 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if P v then v668546 v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 :=
      fun w513829 => mt Ideal.absNorm_eq_zero_iff.1 w513829
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v w573381 => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 w573381).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, v668546 v =
      Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v w573381 => (h3 v w573381).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)

theorem w997907 (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.intValuation (w009707 G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    w009707 G x y ∈ v.asIdeal := by
  refine (v.intValuation_lt_one_iff_mem _).1 (h.trans_le (pow_le_one₀ zero_le ?_))
  exact max_le (v.intValuation_le_one x) (v.intValuation_le_one y)

theorem w537331 (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    (v : HeightOneSpectrum (𝓞 F))
    (w573381 : w009707 G x y ∈ v.asIdeal)
    (h : ¬ v.intValuation (w009707 G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    Ideal.span {x, y} ≤ v.asIdeal := by
  have h1 := (v.intValuation_lt_one_iff_mem _).2 w573381
  have hm : max (v.intValuation x) (v.intValuation y) < 1 := by
    refine lt_of_le_of_ne (max_le (v.intValuation_le_one x) (v.intValuation_le_one y)) fun e => h ?_
    rw [e, one_pow]
    exact h1
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  exacts [(v.intValuation_lt_one_iff_mem _).1 ((le_max_left _ _).trans_lt hm),
    (v.intValuation_lt_one_iff_mem _).1 ((le_max_right _ _).trans_lt hm)]

open Classical in
theorem w724756 (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.intValuation (w009707 G x y) < max (v.intValuation x) (v.intValuation y) ^ q →
        v ∈ T) :
    finrank ℚ F * w708932 q G x y = ∑ v ∈ T,
      if v.intValuation (w009707 G x y) < max (v.intValuation x)
          (v.intValuation y) ^ q then v668546 v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [w708932, mul_div_cancel₀ _ hd, finsum_congr fun v => finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun v w573381 => hT v ?_
  by_contra hb
  exact w573381 (ite_eq_right hb)

end w107227
open w107227

theorem w868170 : w107227 := by
  classical
  intro F _ _ q G x y hy h0
  obtain ⟨T, hT⟩ := w526564 h0
  have w513829 : (Ideal.span {x, y} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hy (Ideal.span_eq_bot.1 h y (by simp))
  have h1 := w896254 hT
  have h2 := w964396 w513829 T (P := fun v => Ideal.span {x, y} ≤ v.asIdeal) fun _ h => h
  rw [w724756 q G x y fun v h => hT v (w997907 q G x y v h)]
  refine h1.trans (le_trans ?_ (add_le_add le_rfl h2))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := v508280 v
  by_cases w573381 : w009707 G x y ∈ v.asIdeal
  · rw [ite_eq_left w573381]
    by_cases hp : v.intValuation (w009707 G x y) < max (v.intValuation x) (v.intValuation y) ^ q
    · rw [ite_eq_left hp]
      split_ifs <;> linarith
    · rw [ite_eq_right hp, ite_eq_left (w537331 q G x y v w573381 hp)]
      linarith
  · rw [ite_eq_right w573381]
    split_ifs <;> linarith

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField IsDedekindDomain

namespace w676265

theorem w579556 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (c x y : R) : w009707 G (c * x) (c * y) = c ^ q * w009707 G x y := by
  have w167635 : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold w009707
  rw [w167635, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w473610 {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (w009707 G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (w009707 G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have w107972 : b ^ q * w009707 G a₁ μ = μ ^ q * w009707 G a b := by
    rw [← w579556 hG, ← w579556 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (w009707 G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (w009707 G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation w107972
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr
      (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have w612032 : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr
      (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ w612032]

end w676265

theorem w497479 : w676265 := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold w708932
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (w676265.w473610 hG hb hμ h v)]

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField IsDedekindDomain

namespace w411719

variable {F : Type} [Field F] [NumberField F]

theorem w987650 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem w144960 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) =
        max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (w987650 v j x y) (le_max_right _ _))
      (max_le ?_ (le_max_right _ _))
  have h := w987650 v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end w411719

open w411719 in
theorem w255661 : w411719 := by
  intro hS F _ _ q G j x y
  have w107972 := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold w708932
  simp only [w107972, w144960]

end w439130.w000119

end
