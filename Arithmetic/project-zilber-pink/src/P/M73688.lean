import P.M86903

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w119390
open NumberField Finset
open Module (finrank)
open E (w870640)
open w209888.w119390 (w800825)
variable {K : Type} [Field K]
open E.w628956 mixedEmbedding
open scoped NNReal nonZeroDivisors IntermediateField
variable [NumberField K]

theorem small (K : Type) [Field K] [NumberField K] : ∃ b : Module.Basis (Fin (finrank ℚ K)) ℚ K, ∀ i, IsIntegral ℤ (b i) ∧
    ∀ φ : K →+* ℂ, ‖φ (b i)‖ ≤ (((discr K).natAbs * 2 ^ finrank ℚ K + 2) ^ finrank ℚ K : ℕ) := by
  have mk : minkowskiBound K ↑1 < (((discr K).natAbs * 2 ^ finrank ℚ K + 1 : ℕ) : ℝ≥0) := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one, FractionalIdeal.absNorm_one,
      Rat.cast_one, ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
    refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.2 (Nat.cast_lt.2 (Nat.lt_succ_self _)))
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
    refine mul_le_mul' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' (by simp))).trans ?_) le_rfl
    rw [← NNReal.natCast_natAbs, ENNReal.coe_le_coe, NNReal.sqrt_le_iff_le_sq, ← Nat.cast_pow, Nat.cast_le]
    exact Nat.le_self_pow two_ne_zero _
  generalize (discr K).natAbs * 2 ^ finrank ℚ K = B at mk ⊢
  obtain ⟨a, a1, a2⟩ : ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ ∀ w : InfinitePlace K, w a ≤ B + 2 := by
    have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
    rcases (Classical.arbitrary (InfinitePlace K)).isReal_or_isComplex with h | h
    · refine (exists_primitive_element_lt_of_isReal K h (mk.trans_le (le_mul_of_one_le_left'
        (ENNReal.one_le_coe_iff.2 (one_le_convexBodyLTFactor K))))).imp fun a c => ⟨c.1, fun w => (c.2 w).le.trans ?_⟩
      push_cast
      exact max_le (by linarith) (by linarith)
    refine (exists_primitive_element_lt_of_isComplex K h (mk.trans_le (le_mul_of_one_le_left'
      (ENNReal.one_le_coe_iff.2 (one_le_convexBodyLT'Factor K))))).imp fun a c => ⟨c.1, fun w => (c.2 w).le.trans
        (Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩)⟩
    push_cast
    nlinarith
  have li := linearIndependent_pow (K := ℚ) (a : K)
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq ℚ _).1 a1] at li
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ li (Fintype.card_fin _), fun i => ?_⟩
  rw [basisOfLinearIndependentOfCardEqFinrank', Module.Basis.mk_apply]
  refine ⟨a.isIntegral_coe.pow _, fun φ => ?_⟩
  rw [map_pow, norm_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  exact (pow_le_pow_left₀ (norm_nonneg _) (a2 (.mk φ)) _).trans
    (pow_le_pow_right₀ (one_le_two.trans (le_add_of_nonneg_left B.cast_nonneg)) i.2.le)
theorem w410811 {I : Ideal (𝓞 K)} (w648101 : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 ∧
    |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| ≤ I.absNorm * 2 ^ finrank ℚ K * (discr K).natAbs := by
  obtain ⟨x, x1, x0, h⟩ := exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr K
    (FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero w648101⟩)
  obtain ⟨x, w838305, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 x1
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_abs, Rat.cast_natCast, mul_div_assoc] at h
  refine ⟨x, w838305, fun z => x0 (by rw [z, map_zero]), h.trans (mul_le_mul ((mul_le_of_le_one_right (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le_pow _) (by positivity))).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) ((div_le_iff₀ Real.pi_pos).2 (by linarith [Real.two_le_pi])) _).trans
        (pow_le_pow_right₀ one_le_two (by have := InfinitePlace.card_add_two_mul_card_eq_rank K; omega))) (Nat.cast_nonneg _)))
    (Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩) (Real.sqrt_nonneg _) (by positivity))⟩
  have : ((discr K).natAbs : ℝ) ≤ ((discr K).natAbs : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
  simpa only [Nat.cast_natAbs, Int.cast_abs] using this
theorem w891823 {I : Ideal (𝓞 K)} (w648101 : I ≠ ⊥) {z : 𝓞 K} (h : z ∈ I) {q : ℕ} (q0 : 0 < q) : ∃ π ∈ I, π ≠ 0 ∧ (q : 𝓞 K) ∣ z - π ∧
    (Ideal.span {π}).absNorm ≤ I.absNorm * (2 ^ finrank ℚ K * (discr K).natAbs * (q * (finrank ℚ K *
      (2 * ((discr K).natAbs * 2 ^ finrank ℚ K + 2) ^ finrank ℚ K))) ^ finrank ℚ K) := by
  obtain ⟨b, hb⟩ := small K
  obtain ⟨x, x1, x0, w838305⟩ := w410811 w648101
  generalize ((discr K).natAbs * 2 ^ finrank ℚ K + 2) ^ finrank ℚ K = H at hb ⊢
  have n : (x : K) * q ≠ 0 := mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 x0) (Nat.cast_ne_zero.2 q0.ne')
  obtain ⟨c, hc⟩ : ∃ c : _ → ℚ, ∑ i, c i • b i = z / (x * q) := ⟨_, b.sum_repr _⟩
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 K, (y : K) = ∑ i, ((⌊c i⌋ - 1 : ℤ) : ℚ) • b i :=
    ⟨⟨∑ i, ((⌊c i⌋ - 1 : ℤ) : ℚ) • b i, IsIntegral.sum _ fun i _ => by
      rw [Int.cast_smul_eq_zsmul]; exact (hb i).1.zsmul _⟩, rfl⟩
  have e : ((z - x * (q * y) : 𝓞 K) : K) = x * (q * ∑ i, (Int.fract (c i) + 1) • b i) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_mul, map_natCast,
      ← mul_div_cancel₀ (algebraMap _ K z) n, ← hc, mul_assoc, ← mul_sub, ← mul_sub,
      show algebraMap _ K y = _ from hy, ← sum_sub_distrib]
    exact congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun i _ => by
      rw [← sub_smul, Int.cast_sub, Int.cast_one, Int.fract, sub_add]))
  refine ⟨_, sub_mem h (I.mul_mem_right (q * y) x1), fun w => ?_, ⟨x * y, by ring⟩, (Nat.cast_le (α := ℝ)).1 ?_⟩
  · rw [w, RingOfIntegers.coe_eq_algebraMap, map_zero, ← mul_assoc, eq_comm, mul_eq_zero, or_iff_right n] at e
    exact (add_pos_of_nonneg_of_pos (Int.fract_nonneg _) one_pos).ne'
      (Fintype.linearIndependent_iff.1 b.linearIndependent _ e ⟨0, Module.finrank_pos⟩)
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, Algebra.coe_norm_int, e, map_mul,
    Rat.cast_mul, abs_mul]
  refine (mul_le_mul w838305 (v798563 (R := q * (finrank ℚ K * (2 * H))) fun φ => ?_) (abs_nonneg _) (by positivity)).trans_eq
    (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc])
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, map_sum]
  refine mul_le_mul_of_nonneg_left (((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (2 * H : ℝ) fun i _ => ?_)).trans_eq (by
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul])) q.cast_nonneg
  rw [Algebra.smul_def, eq_ratCast, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast]
  refine mul_le_mul ?_ ((hb i).2 φ) (norm_nonneg _) zero_le_two
  exact_mod_cast abs_le.2 ⟨by linarith [Int.fract_nonneg (c i)], by linarith [Int.fract_lt_one (c i)]⟩
theorem v709014 {Ω : Type} [Field Ω] (v : Val Ω) (i i' : K →+* Ω) {l : ℕ} (w702372 : l ≠ 0) (l1 : v.ν l < 1)
    (h : ∀ y : 𝓞 K, v.ν (i y) < 1 → v.ν (i' y) < 1) (z : K) : v.ν (i' z) < 1 ↔ v.ν (i z) < 1 := by
  let _ := v.ν.toNormedField
  have : IsUltrametricDist Ω := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm v.w173738
  have le : ∀ (i : K →+* Ω) (y : 𝓞 K), v.ν (i y) ≤ 1 := fun i y => w635405 v (map_isIntegral_int i y.isIntegral_coe)
  have pr := fun i : K →+* Ω => w676215 (i.comp (algebraMap (𝓞 K) K)) (le i)
  have ne : v269580 (i.comp (algebraMap (𝓞 K) K)) (le i) ≠ ⊥ := (Submodule.ne_bot_iff _).2
    ⟨l, (congrArg v.ν (map_natCast _ l)).trans_lt l1, Nat.cast_ne_zero.2 w702372⟩
  have e := SetLike.ext_iff.1 (((pr i).isMaximal ne).eq_of_le (pr i').ne_top fun y => h y)
  obtain ⟨n, d, w⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨_, pr i, ne⟩ z
  have d1 : v.ν (i d.1) = 1 := (le i _).antisymm (not_lt.1 d.2)
  have d2 : v.ν (i' d.1) = 1 := (le i' _).antisymm (not_lt.1 (mt (e _).2 d.2))
  rcases w with w | w
  · have k : ∀ i : K →+* Ω, v.ν (i d.1) = 1 → v.ν (i z) = v.ν (i n) := fun i c => by
      rw [← show z * d.1 = n from w, map_mul, map_mul, c, mul_one]
    rw [k i d1, k i' d2]
    exact (e n).symm
  have k : ∀ i : K →+* Ω, v.ν (i d.1) = 1 → ¬ v.ν (i z) < 1 := fun i c u => by
    rw [← show z * n = d.1 from w, map_mul, map_mul] at c
    exact ((mul_le_of_le_one_right (v.ν.nonneg _) (le i n)).trans_lt u).ne c
  exact iff_of_false (k i' d2) (k i d1)
def w504786 (v : Val ℂ) (ι : K →+* ℂ) (t : ℕ) : Ideal (𝓞 K) where
  carrier := {x | v.ν (ι x) * t ≤ 1}
  add_mem' {x y} a b := (mul_le_mul_of_nonneg_right ((congrArg v.ν (map_add (ι.comp (algebraMap _ K)) x y)).trans_le (v.w173738 _ _))
    t.cast_nonneg).trans ((max_mul_of_nonneg _ _ t.cast_nonneg).trans_le (max_le a b))
  zero_mem' := by simp
  smul_mem' c x a := by
    rw [Set.mem_setOf_eq, smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, map_mul, mul_assoc]
    exact mul_le_one₀ (w635405 v (map_isIntegral_int ι c.isIntegral_coe)) (mul_nonneg (v.ν.nonneg _) t.cast_nonneg) a
theorem w392407 {n d q D : ℕ} (h : n ≤ d) : 2 ^ n * D * (q * (n * (2 * (D * 2 ^ n + 2) ^ n))) ^ n ≤
    (q + D + 2) ^ (d + 1 + (1 + (d + (1 + (1 + d) * d))) * d) := by
  have w857491 : ∀ {a b}, a ≤ b → 0 < b → a ^ n ≤ b ^ d := fun a b => (Nat.pow_le_pow_left a n).trans (Nat.pow_le_pow_right b h)
  have t : 2 ≤ q + D + 2 := by omega
  have a := w857491 t (by omega)
  simp only [pow_add, pow_mul, pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul a (by omega)) (w857491 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul
    (h.trans (Nat.lt_pow_self t).le) (Nat.mul_le_mul t (w857491 (le_trans (by nlinarith [Nat.one_le_two_pow (n := n)])
      (Nat.mul_le_mul (show D + 2 ≤ q + D + 2 by omega) a)) (by positivity))))) (by positivity))
theorem v500975 : w447711 := fun d => ⟨_, fun F _ q 𝓛 a v hd q0 hq => by
  classical
  have le : ∀ l (i : F →+* ℂ) (y : 𝓞 F), (v l).ν (i y) ≤ 1 := fun l i y => w635405 _ (map_isIntegral_int i y.isIntegral_coe)
  have nn : ∀ l (n : ℕ), (v l).ν n = ‖(n : ℚ_[l])‖ := fun l n => by rw [← (v l).nm, map_natCast (v l).κ]
  have n1 : ∀ l (i : F →+* ℂ), (v l).ν (i ((l.1 ^ a l : ℕ) : 𝓞 F)) * (l.1 ^ a l : ℕ) = 1 := fun l i => by
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast i, nn, Nat.cast_pow, Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow]
  obtain ⟨I, hI⟩ : ∃ I : Ideal (𝓞 F), ∀ x, x ∈ I ↔ ∀ l ∈ 𝓛, x ∈ w504786 (v l).toVal (algebraMap F ℂ) (l.1 ^ a l) :=
    ⟨⨅ l ∈ 𝓛, _, fun x => (Submodule.mem_iInf _).trans (forall_congr' fun _ => Submodule.mem_iInf _)⟩
  have w269440 : ∀ s : Finset Nat.Primes, ∀ l ∈ s, ((∏ l ∈ s, l.1 ^ a l : ℕ) : 𝓞 F) ∈ w504786 (v l).toVal (algebraMap F ℂ) (l.1 ^ a l) :=
    fun s l c => Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (dvd_prod_of_mem _ c)) (n1 l _).le
  obtain ⟨u, w, e⟩ := Nat.Coprime.cast (R := 𝓞 F) (Nat.Coprime.prod_left fun (l : Nat.Primes) (c : l ∈ 𝓛) =>
    (l.2.coprime_iff_not_dvd.2 (hq l c)).pow_left (a l))
  have w648101 : I ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨_, (hI _).2 (w269440 𝓛), Nat.cast_ne_zero.2
    (prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ l.2.ne_zero)⟩
  obtain ⟨π, w553975, w837908, ⟨w', e'⟩, w358770⟩ := w891823 w648101 (I.mul_mem_left u ((hI _).2 (w269440 𝓛))) q0
  replace e : π - 1 = q * (-w - w') := by linear_combination e - e'
  obtain ⟨J, w513829⟩ := Ideal.dvd_span_singleton.2 w553975
  have p := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (mt Ideal.span_singleton_eq_bot.1 w837908))
  rw [w513829, map_mul] at p w358770
  refine ⟨algebraMap F ℂ π, J.absNorm, (π : F).2, Nat.pos_of_ne_zero (right_ne_zero_of_mul p.ne'),
    (Nat.le_of_mul_le_mul_left w358770 (Nat.pos_of_ne_zero (left_ne_zero_of_mul p.ne'))).trans (w392407 hd),
    Nat.coprime_of_dvd fun r r1 r2 w080042 => ?_, ?_, fun l σ k c => ?_⟩
  · obtain ⟨P, w747348, w583709, w462446⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' r1 J r2
    have := Ideal.mem_comap.1 (w583709.ge (Ideal.mem_span_singleton_self _))
    rw [map_natCast] at this
    have := sub_mem (Ideal.dvd_span_singleton.1 (w462446.trans (Dvd.intro_left _ w513829.symm)))
      (P.mem_of_dvd ((Nat.cast_dvd_cast w080042).trans ⟨_, e⟩) this)
    exact w747348.ne_top ((Ideal.eq_top_iff_one _).2 (by rwa [sub_sub_cancel] at this))
  · have := congrArg ((algebraMap F ℂ).comp (algebraMap (𝓞 F) F)) e
    rw [map_sub, map_one, map_mul, map_natCast] at this
    rw [show algebraMap F ℂ π - 1 = _ from this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact map_isIntegral_int (algebraMap F ℂ) (RingOfIntegers.isIntegral_coe _)
  obtain ⟨i, hi⟩ : ∃ i : F →+* ℂ, ∀ z, σ (algebraMap F ℂ z) = i z := ⟨σ.toRingHom.comp (algebraMap F ℂ), fun _ => rfl⟩
  have lo : ∀ y : 𝓞 F, (l ∈ 𝓛 → y ∈ w504786 (v l).toVal (algebraMap F ℂ) (l.1 ^ a l)) → (v l).ν (i y) * l.1 ^ k = 1 →
      (v l).ν J.absNorm ≤ (v l).ν (i π) * l.1 ^ k := fun y w223984 y2 => by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (w513829.ge (Ideal.mul_mem_mul ((hI (y * (∏ l ∈ 𝓛.erase l, l.1 ^ a l : ℕ))).2
      fun l' b => (eq_or_ne l' l).elim (fun g => by subst g; exact Ideal.mul_mem_right _ _ (w223984 b)) fun g =>
        Ideal.mul_mem_left _ _ (w269440 _ l' (mem_erase.2 ⟨g, b⟩))) J.absNorm_mem))
    have := congrArg (fun x : 𝓞 F => (v l).ν (i x) * l.1 ^ k) ht
    simp only [map_mul, map_natCast] at this
    have t1 : (v l).ν (∏ l ∈ 𝓛.erase l, l.1 ^ a l : ℕ) = 1 := (nn l _).trans (Padic.norm_natCast_eq_one_iff.2
      (Nat.Coprime.prod_right fun l' b => ((Nat.coprime_primes l.2 l'.2).2
        (Subtype.coe_ne_coe.2 (ne_of_mem_erase b).symm)).pow_right _))
    rw [t1, mul_one, mul_right_comm, y2, one_mul] at this
    exact this.trans_le (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ((v l).ν.nonneg _) (le l i t)) (by positivity))
  rw [hi]
  rcases c with ⟨rfl, c, ρ, c1, c2⟩ | ⟨rfl, c⟩
  · refine ⟨lo _ (fun _ => (n1 l _).le) (by rw [← Nat.cast_pow l.1 (a l) (α := ℝ)]; exact n1 l i), ?_⟩
    rw [← hi, show σ (algebraMap F ℂ π) = ρ (algebraMap F ℂ π) from c2 _ (π : F).2, (v l).iso ρ c1, ← Nat.cast_pow]
    exact (hI π).1 w553975 l c
  refine ⟨?_, by rw [pow_zero, mul_one]; exact le l i π⟩
  by_cases g : l ∈ 𝓛
  swap
  · exact lo 1 (fun b => (g b).elim) (by simp)
  obtain ⟨y, hy⟩ := not_forall.1 fun b => c ⟨g, ((v l).w391106 σ F inferInstance fun z m => by
    rw [show σ z = _ from hi ⟨z, m⟩]
    exact v709014 (v l).toVal (algebraMap F ℂ) i l.2.ne_zero ((nn l _).trans_lt Padic.norm_p_lt_one) b ⟨z, m⟩).imp
      fun ρ t => ⟨t.1, fun z m => (t.2 z m).symm⟩⟩
  obtain ⟨w223984, y2⟩ := Classical.not_imp.1 hy
  have p' : (0 : ℝ) < (l.1 ^ a l : ℕ) := Nat.cast_pos.2 (Nat.pow_pos l.2.pos)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 p') w223984
  refine lo (y ^ N) (fun _ => (le_div_iff₀ p').1 (le_of_eq_of_le ?_ hN.le)) ?_
  · simp only [map_pow]
  · simp only [map_pow, (le l i y).antisymm (not_lt.1 y2), one_pow, pow_zero, mul_one]⟩

end w581521.w608183.w119390
