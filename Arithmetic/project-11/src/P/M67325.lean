import P.M26910
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130

theorem w431141 (w675665 : w510321) (hTS : w788963) : w683539 w248940 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T w461042 y _hy a J w439617 w158765 w672631 w472461 w107972 w556473 w513829
  have hN1 : 1 ≤ N := by omega
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w751008 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have w367731 : 2 ≤ w780044 N t := w619538 hN1
  obtain ⟨v₀⟩ := w344309 (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (w461042 v₀).elim0)
  have w003307 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (w003307 v).le
  have w679236 : ∀ g, (Ideal.absNorm (w785212 N q t hN1 T w461042 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => w163665 N q t hN1 w461042 a v = g), (Ideal.absNorm
          v.maximalIdeal.asIdeal : ℝ) ^ w119130 (w780044 N t) (a v) := by
    intro g
    simp only [w785212, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have w631038 : ∀ g, (0 : ℝ) < Ideal.absNorm (w785212 N q t hN1 T w461042 a g) := by
    intro g
    rw [w679236]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [w003307 v]) _
  have w304639 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (w785212 N q t hN1 T w461042 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (w785212 N q t hN1 T w461042 a g) := by exact_mod_cast w631038 g
    exact_mod_cast h
  have w591960 : ∀ g, w785212 N q t hN1 T w461042 a g ≠ ⊥ := by
    intro g h
    have h1 := w631038 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have w977939 : ∀ g, Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a g)) = ∑ v ∈ T.filter (fun
      v => w163665 N q t hN1 w461042 a v = g),
      (w119130 (w780044 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [w679236, Real.log_prod (fun v _ => (pow_pos (by linarith [w003307 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have w602379 : ∀ v ∈ T, (w119130 (w780044 N t) (a v) : ℝ) ≤ ((∑ i, a v i : ℕ) : ℝ) := fun v w573381 => by
    have h2 := w158765 v w573381
    exact_mod_cast (w022040 N (w780044 N t) (a v) w367731).2.2.2 (by omega)
  have w067121 : ∑ g, Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a g)) ≤ 6 * (d :
      ℝ) * N * J := by
    calc ∑ g, Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a g)) = ∑ v ∈ T,
          (w119130 (w780044 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
          simp_rw [w977939]
          exact Finset.sum_fiberwise T (w163665 N q t hN1 w461042 a) _
      _ ≤ w508213 T a := Finset.sum_le_sum fun v w573381 => mul_le_mul_of_nonneg_right (w602379 v w573381) (hlg
          v)
      _ ≤ _ := w472461
  have w679438 : ∀ g, Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a g)) ≤ 6 * (d :
      ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (w304639 g')) (Finset.mem_univ g)).trans w067121
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have w054555 : 1 ≤ w715702 B := le_max_left _ _
  have w240610 : 0 ≤ Real.log (w715702 B) := Real.log_nonneg w054555
  have hH : w758976 B = 1 + Real.log |(discr F : ℝ)| + Real.log (w715702 B) := rfl
  have w119855 : 1 ≤ w758976 B := by rw [hH]; linarith
  have hS0 : 0 ≤ w730594 F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w126156 : w730594 F d ≤ w087953 d * w758976 B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have w632629 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) w513829
  have w133564 : ∀ X Y : ℕ, X ≤ 2 + w823957 N q t * d + (d + 2) * w710829 N q t * w823957 N q t +
      w710829 N q t * w823957 N q t * d + w823957 N q t + w818331 N t * w823957 N q t * d + w818331 N t * d →
      Y ≤ N + 1 → w087953 d * X + Y ≤ w248940 N q d t u := by
    intro X Y hX hY
    unfold w248940
    have := Nat.mul_le_mul_left (w087953 d) hX
    omega
  have w472424 : ∀ X Y : ℕ, w087953 d * X + Y ≤ w248940 N q d t u →
      (X : ℝ) * w730594 F d + Y * w758976 B ≤ (w248940 N q d t u : ℝ) * w758976 B := by
    intro X Y h
    have h1 : ((w087953 d * X + Y : ℕ) : ℝ) * w758976 B ≤ (w248940 N q d t u : ℝ) * w758976 B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * w730594 F d ≤ X * (w087953 d * w758976 B) := mul_le_mul_of_nonneg_left w126156
        (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have w159584 : w730594 F d ≤ J := by
    have h := w472424 1 0 (w133564 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ w785212 N q t hN1 T w461042 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (w730594 F d) * (Ideal.absNorm (w785212 N q t hN1 T w461042 a g) : ℝ) ^ ((1
          : ℝ) / d) :=
    fun g => w507019 d F hd (w785212 N q t hN1 T w461042 a g) (w591960 g)
  choose w916375 w459517 w235109 w878530 using hsg
  have w926313 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {w916375 g} = w785212 N q t hN1 T w461042 a g * m := fun
      g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (w785212 N q t hN1 T w461042 a g)).mpr
        (w459517 g))
  choose m hm using w926313
  have w708502 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact w235109 g h1
  have w194011 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => w708502 g (Ideal.absNorm_eq_zero_iff.mp h)
  have w906811 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast w194011 g
  obtain ⟨M, w357003⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have w415955 : 0 < M := by
    rw [w357003]
    exact Finset.prod_pos fun g _ => by exact_mod_cast w194011 g
  have w377352 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr (by
        simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (w377352 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [w357003]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (w916375 g) : ℝ)| = (Ideal.absNorm (w785212 N q t hN1 T w461042 a g)
      : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (w916375 g)).natAbs : ℝ) = |(Algebra.norm ℤ (w916375 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have w350018 : ∀ g, v896959.w168457 (w916375 g) ≤ w730594 F d + Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a
      g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (w730594 F d) * (Ideal.absNorm (w785212 N q t hN1 T w461042 a g) : ℝ) ^ ((1
        : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0) (Real.one_le_rpow (w304639 g) (by
          positivity))
    refine (w319334 (w916375 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact w878530 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (w631038 g) _).ne', Real.log_exp,
        Real.log_rpow (w631038 g)]
      ring
  have w148125 : ∀ g, v896959.w168457 (w916375 g) ≤ w730594 F d + 6 * N * J := by
    intro g
    have h1 := w350018 g
    have h2 : Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [w679438 g]
    linarith
  have w425990 : ∑ g, v896959.w168457 (w916375 g) ≤ w823957 N q t * w730594 F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [w067121]
    calc ∑ g, v896959.w168457 (w916375 g) ≤ ∑ g, (w730594 F d + Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a
           g)) / d) :=
          Finset.sum_le_sum fun g _ => w350018 g
      _ = w823957 N q t * w730594 F d + (∑ g, Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a
          g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, w381101,
              Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have w496657 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * w730594 F d := by
    intro g
    have h1 := (w476106 d F hd (w916375 g)).1
    have hpos : 0 < |(Algebra.norm ℤ (w916375 g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (w631038 g) (by linarith [w906811 g])
    have h2 : Real.log |(Algebra.norm ℤ (w916375 g) : ℝ)| ≤ w439130.v023688 (Algebra.norm ℤ (w916375 g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (w631038 g).ne' (by linarith [w906811 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (w350018 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (w730594 F d + Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a g)) / d) =
        d * w730594 F d + Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a g)) := by
      field_simp
    linarith
  have w260099 : Real.log (M : ℝ) ≤ w823957 N q t * d * w730594 F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [w357003, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (w194011 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : w111218 N q (w818331 N t), (d : ℝ) * w730594 F d :=
          Finset.sum_le_sum fun g _ => w496657 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, w381101, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have w840199 : w439130.v023688 M = Real.log M := by
    unfold w439130.v023688
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : w111218 N q (w818331 N t)) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ w818331 N t * ∑ j, B g.1 i j * y b j = w916375 g ^ (g.2 i : ℕ) * z := by
    intro g i b
    have w844436 : w785212 N q t hN1 T w461042 a g ^ (g.2 i : ℕ) ∣ Ideal.span {∑ j, B g.1 i j * y b
        j} := by
      unfold w785212
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ w920957
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          w920957 ((FinitePlace.maximalIdeal_inj v v').mp (IsDedekindDomain.HeightOneSpectrum.ext
                  h))).pow
      · intro v w573381
        obtain ⟨w674706, w173606⟩ := Finset.mem_filter.mp w573381
        apply w460835
        have hf : w461042 v = g.1 := by rw [← w173606]; rfl
        have he : (g.2 i : ℕ) = w709325 (w780044 N t) (a v) i := by rw [← w173606]; rfl
        have h1 := w107972 v w674706 i b
        rw [hf] at h1
        have w646658 : w577833 B g.1 i (fun j => ((y b j : 𝓞 F) : F)) = ((∑ j, B g.1 i j * y b j : 𝓞
            F) : F) := by
          simp only [w577833, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [w646658] at h1
        have w759457 : w119130 (w780044 N t) (a v) * (g.2 i : ℕ) ≤ a v i := by
          rw [he]
          exact Nat.mul_div_le (a v i) _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [w003307 v]) _) (pow_le_pow_right₀ (w003307 v).le
            w759457))
    have w641729 : m g ^ (g.2 i : ℕ) ∣ Ideal.span {(M : 𝓞 F) ^ w818331 N t} := by
      rw [← Ideal.span_singleton_pow]
      exact (pow_dvd_pow _ (Fin.is_le (g.2 i))).trans (pow_dvd_pow_of_dvd (hmM g) _)
    have w157548 : Ideal.span {w916375 g ^ (g.2 i : ℕ)} ∣
        Ideal.span {(M : 𝓞 F) ^ w818331 N t * ∑ j, B g.1 i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm g, mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (w785212 N q t hN1 T w461042 a g ^ _)]
      exact mul_dvd_mul w641729 w844436
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp w157548
  choose w580876 w315725 using hrel
  have hW : ∀ v : FinitePlace F, ∃ g, v (((M ^ w710829 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ g' ∈ Finset.univ.erase g, w916375 g' ^ w598375 N q t g' : 𝓞 F) : F) := by
    intro v
    refine ⟨w163665 N q t hN1 w461042 a v, ?_⟩
    have hnot : ¬ (∏ g' ∈ Finset.univ.erase (w163665 N q t hN1 w461042 a v), w785212 N q t hN1 T
        w461042 a g' ^ w598375 N q t g') ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g', hg', hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have w573381 := w685437 v (T.filter (fun v' => w163665 N q t hN1 w461042 a v' =
          g')) (fun v' => w119130 (w780044 N t) (a v'))
        (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp hg').1 (Finset.mem_filter.mp w573381).2.symm
    obtain ⟨z, w453528, w138866⟩ := SetLike.not_le_iff_exists.mp hnot
    apply w365170 v z _ _ w138866
    have e1 : ∀ g', Ideal.span {w916375 g' ^ w598375 N q t g'} =
        w785212 N q t hN1 T w461042 a g' ^ w598375 N q t g' * m g' ^ w598375 N q t g' := by
      intro g'
      rw [← Ideal.span_singleton_pow, hm g', mul_pow]
    have w157548 : Ideal.span {∏ g' ∈ Finset.univ.erase (w163665 N q t hN1 w461042 a v), w916375 g' ^
        w598375 N q t g'} ∣
        (∏ g' ∈ Finset.univ.erase (w163665 N q t hN1 w461042 a v), w785212 N q t hN1 T w461042 a g' ^
            w598375 N q t g') *
          Ideal.span {((M ^ w710829 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g' ∈ Finset.univ.erase (w163665 N q t hN1 w461042 a v), m g' ^ w598375 N q t g'
          ∣ ∏ g' ∈ Finset.univ.erase (w163665 N q t hN1 w461042 a v), Ideal.span {((Ideal.absNorm
              (m g') : ℤ) : 𝓞 F)} ^ w710829 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g' _ =>
              (pow_dvd_pow_of_dvd (w377352 g') _).trans (pow_dvd_pow _ (w167582 N q t g'))
        _ ∣ ∏ g', Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ w710829 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = Ideal.span {((M ^ w710829 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, w357003]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp w157548 (Ideal.mul_mem_mul w453528 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, w666939, w588766⟩ := w675665 d F hd (w111218 N q (w818331 N t)) (fun g => w916375 g ^ w598375 N q t g)
    (M ^ w710829 N q t) (fun g => pow_ne_zero _ (w235109 g)) (pow_ne_zero _ w415955.ne') hW

  have w659683 : ∀ g, 0 ≤ v896959.w168457 (w916375 g) := fun g => w193309 (w916375 g)
  have hwb := w828762 N q d t hN hq w110546
  have w274851 : w439130.v023688 M ≤ (w248940 N q d t u : ℝ) * w758976 B := by
    have h := w472424 (w823957 N q t * d) 0 (w133564 _ 0 (by omega) (by omega))
    push_cast at h
    rw [w840199]
    linarith
  have w594722 : ∀ g, v896959.w168457 (w916375 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := w148125 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left (mul_nonneg (by positivity)
        w632629) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) w632629
    linarith
  have w137796 : ∀ g, v896959.w168457 (A g) ≤ w951485 N q d t * J := by
    intro g
    have h1 := w588766 g
    have hV : ∑ g', v896959.w168457 (w916375 g' ^ w598375 N q t g') ≤ w710829 N q t * (w823957 N q t * w730594 F d + 6
        * N * J) := by
      calc ∑ g', v896959.w168457 (w916375 g' ^ w598375 N q t g') ≤ ∑ g', (w710829 N q t : ℝ) * v896959.w168457 (w916375 g') :=
            Finset.sum_le_sum fun g' _ => (w289750 _ _).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast w167582 N q t g') (w659683 g'))
        _ = w710829 N q t * ∑ g', v896959.w168457 (w916375 g') := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left w425990 (Nat.cast_nonneg _)
    have hx : w439130.v023688 (M ^ w710829 N q t) ≤ w710829 N q t * (w823957 N q t * d * w730594 F d) := by
      have w844882 : (1 : ℝ) ≤ ((M ^ w710829 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold w439130.v023688
      rw [abs_of_pos (by linarith), max_eq_right w844882]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left w260099 (Nat.cast_nonneg _)
    simp only [w381101] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := w472424 ((d + 2) * w710829 N q t * w823957 N q t + w710829 N q t * w823957 N q t * d +
        w823957 N q t + 1) 0
      (w133564 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * w710829 N q t + 1 : ℕ) : ℝ) * J ≤ w951485 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) w632629
    push_cast at h5
    linarith
  have w626951 : ∀ g i b, v896959.w168457 (w580876 g i b) ≤ w951485 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J) := fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos
          (le_max_left _ _))).mp (w556473 b' j))
    have w659220 : ∀ j, house ((B g.1 i j : 𝓞 F) : F) ≤ w715702 B := fun j => by
      unfold w715702
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g.1 ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g.1 i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g.1 i j' : 𝓞 F) : F)).bddAbove j
    have w017120 : house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) ≤
        N * (w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g.1 i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (w659220 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * v896959.w168457 (w916375 g))) with hc0
    have w826582 : 0 < c0 := Real.exp_pos _
    have w413215 : c0 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [w659683 g])
    have w055025 := (w476106 d F hd (w916375 g)).2 (w235109 g)
    set Q := (M : ℝ) ^ w818331 N t * (N * (w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J))) with hQ
    set E := Real.exp (w818331 N t * (((d : ℝ) - 1) * v896959.w168457 (w916375 g))) with hE
    have w613851 : c0 ^ w818331 N t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have w146387 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J) := one_le_mul_of_one_le_of_one_le w054555 e1
      have w694113 : (1 : ℝ) ≤ N * (w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) w694113
    have w400209 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith)
        (w659683 g)))
    have w402477 : ∀ φ : F →+* ℂ, ‖φ ((w580876 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((w916375 g : 𝓞 F) : F)‖ := by
        have h := w055025 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((w916375 g : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (w235109 g)))
        calc c0 ≤ Real.exp (Real.log ‖φ ((w916375 g : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have w810129 : ((M : ℤ) : F) ^ w818331 N t * ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) =
          ((w916375 g : 𝓞 F) : F) ^ (g.2 i : ℕ) * ((w580876 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (w315725 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) w810129
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ w818331 N t ≤ ‖φ ((w916375 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
        (pow_le_pow_of_le_one w826582.le w413215 (Fin.is_le (g.2 i))).trans (pow_le_pow_left₀ w826582.le
            hw _)
      have w679918 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [w679918] at hn
      have w286368 := norm_nonneg (φ ((w580876 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((w580876 g i b : 𝓞 F) : F)‖ * c0 ^ w818331 N t ≤ Q := by
        rw [hQ]
        calc ‖φ ((w580876 g i b : 𝓞 F) : F)‖ * c0 ^ w818331 N t ≤
              ‖φ ((w580876 g i b : 𝓞 F) : F)‖ * ‖φ ((w916375 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
              mul_le_mul_of_nonneg_left hce w286368
          _ = (M : ℝ) ^ w818331 N t * ‖φ (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans w017120) (pow_nonneg (by linarith) _)
      calc ‖φ ((w580876 g i b : 𝓞 F) : F)‖ = ‖φ ((w580876 g i b : 𝓞 F) : F)‖ * (c0 ^ w818331 N t * E) := by
             rw [w613851, mul_one]
        _ = (‖φ ((w580876 g i b : 𝓞 F) : F)‖ * c0 ^ w818331 N t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have w463900 := w319334 (w580876 g i b) (Q * E) (one_le_mul_of_one_le_of_one_le w146387
        w400209) w402477
    have w012174 : Real.log (Q * E) = w818331 N t * Real.log M + (Real.log N + (Real.log (w715702 B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + w818331 N t * (((d : ℝ) - 1) * v896959.w168457 (w916375 g)) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ w818331 N t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := mul_pos (by
          linarith) (Real.exp_pos _)
      have w013477 : (0 : ℝ) < N * (w715702 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J)) := mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr w013477).ne' (Real.exp_pos _).ne', Real.log_mul hMr.ne'
          w013477.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne', Real.log_mul (ne_of_gt (by
            linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [w012174] at w463900
    have w456038 : (w818331 N t : ℝ) * Real.log M ≤ w818331 N t * (w823957 N q t * d * w730594 F d) :=
      mul_le_mul_of_nonneg_left w260099 (Nat.cast_nonneg _)
    have w475049 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have w303567 : Real.log (w715702 B) ≤ w758976 B := by rw [hH]; linarith
    have w824431 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have w027522 := mul_le_mul_of_nonneg_right w824431 w632629
    have w353047 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have w629055 : ((d : ℝ) - 1) * v896959.w168457 (w916375 g) ≤ d * (w730594 F d + 6 * N * J) :=
      mul_le_mul (by linarith) (w148125 g) (w659683 g) (by positivity)
    have w839076 := mul_le_mul_of_nonneg_left w629055 (Nat.cast_nonneg (w818331 N t))
    have w670006 : (N : ℝ) ≤ N * w758976 B := le_mul_of_one_le_right (by positivity) w119855
    have h4 := w472424 (w818331 N t * w823957 N q t * d + w818331 N t * d) (N + 1) (w133564 _ _ (by omega) (by
        omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * w818331 N t * d : ℕ) : ℝ) * J ≤ w951485 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) w632629
    push_cast at h5
    linarith

  have w169087 : (w852908 N q t : ℝ) * w940780 T a - w852908 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * w786239 N q * J ≤ ∑ g, (w598375 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (w916375 g) :
          ℝ)| := by
    have hΔ : 24 * (N : ℝ) * (N + 1) ≤ 1 / ((t : ℝ) + 1) * (w780044 N t : ℝ) := by
      have e : 1 / ((t : ℝ) + 1) * (w780044 N t : ℝ) = 24 * N * (N + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        unfold w780044
        push_cast
        ring
      rw [e]
    have w955860 : ∑ P : T, ((∑ i, a P.1 i : ℕ) : ℝ) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) ≤
        6 * (d : ℝ) * N * J := by
      exact (Finset.sum_coe_sort T (fun v => ((∑ i, a v i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))).trans_le w472461
    have h1 := hTS N d (w780044 N t) (w852908 N q t) (w786239 N q) (1 / ((t : ℝ) + 1)) J (↥T) (fun P => a P.1)
      (fun P => Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal)) w367731 (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
      (by positivity) w632629 (fun P => hlg P.1) hΔ w955860
    have c1 : ∑ P : ↥T, (((∑ i, a P.1 i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
          v.maximalIdeal.asIdeal))
    have c2 : ∑ P : ↥T, max 0 ((w852908 N q t : ℝ) * (((∑ i, w709325 (w780044 N t) (a P.1) i : ℕ) : ℝ) -
        1) - w786239 N q) *
          (w119130 (w780044 N t) (a P.1) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, max 0 ((w852908 N q t : ℝ) * (((∑ i, w709325 (w780044 N t) (a v) i : ℕ) : ℝ) - 1) - w786239
            N q) *
          (w119130 (w780044 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => max 0 ((w852908 N q t : ℝ) * (((∑ i, w709325 (w780044 N t) (a v) i :
          ℕ) : ℝ) - 1) -
        w786239 N q) * (w119130 (w780044 N t) (a v) : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal))
    rw [c1, c2] at h1
    have hex : w940780 T a = ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal) := by
      unfold w940780
      refine Finset.sum_congr rfl fun v w573381 => ?_
      have h2 := w158765 v w573381
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have w112793 : ∀ v, (w598375 N q t (w163665 N q t hN1 w461042 a v) : ℝ) = max 0 ((w852908 N q t : ℝ) *
        (((∑ i, w709325 (w780044 N t) (a v) i : ℕ) : ℝ) - 1) - w786239 N q) := fun v =>
      w523104 (w852908 N q t) (∑ i, w709325 (w780044 N t) (a v) i) (w786239 N q)
    have w560031 : ∑ g, (w598375 N q t g : ℝ) * Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a
        g)) = ∑ v ∈ T,
        max 0 ((w852908 N q t : ℝ) * (((∑ i, w709325 (w780044 N t) (a v) i : ℕ) : ℝ) - 1) - w786239 N q) *
          (w119130 (w780044 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      calc ∑ g, (w598375 N q t g : ℝ) * Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a
             g)) = ∑ g, ∑ v ∈ T.filter (fun v => w163665 N q t hN1 w461042 a v = g),
            (w598375 N q t (w163665 N q t hN1 w461042 a v) : ℝ) * (w119130 (w780044 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [w977939 g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v w573381 => ?_
            rw [(Finset.mem_filter.mp w573381).2]
            ring
        _ = ∑ v ∈ T, (w598375 N q t (w163665 N q t hN1 w461042 a v) : ℝ) * (w119130 (w780044 N t) (a
            v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := Finset.sum_fiberwise T
                  (w163665 N q t hN1 w461042 a) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [w112793 v]
    have w079495 : ∑ g, (w598375 N q t g : ℝ) * Real.log (Ideal.absNorm (w785212 N q t hN1 T w461042 a
        g)) ≤
        ∑ g, (w598375 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (w916375 g) : ℝ)| := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hnorm]
      exact Real.log_le_log (w631038 g) (le_mul_of_one_le_right (w631038 g).le (w906811 g))
    have w694113 : (w852908 N q t : ℝ) * d * (1 / ((t : ℝ) + 1)) * J / 4 = w852908 N q t * d * J / (4 * ((t :
        ℝ) + 1)) := by
      field_simp
    rw [hex]
    linarith
  refine ⟨w916375, fun x => w580876 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { w905831 := w415955.ne'
      w721049 := w274851
      w004220 := w235109
      w624367 := fun g i b => w315725 g i b
      w207501 := by
        have h := w666939
        push_cast at h
        exact h
      w637182 := w594722
      w141714 := fun x => w626951 x.1 x.2.1 x.2.2
      w736049 := w137796
      w464261 := w169087 }

end w403962.w560503
