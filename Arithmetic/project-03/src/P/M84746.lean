module
public import P.M38644
public import P.M57314
public import P.M64174
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w247410
open NumberField IsDedekindDomain Module Polynomial
open scoped Nat


theorem w026922 (hI : w040720) (w148780 : w474933) (hU : w449737) :
    w535643 := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ g δ l w w' u π t O hl w815067 w982584 hfin w795580 hcomp w448920 w452736 w237831 w397038
    ht hgen w214339 hres hrank
  classical
  have hsq : ∀ c : L, algebraMap K K' (algebraMap L K c) = algebraMap L' K' (algebraMap L L' c) :=
    fun c => by simpa using RingHom.congr_fun hcomp.1 c
  have hpos : ∀ x : K', x ≠ 0 → 0 < O.valuation x := fun x hx => (Valuation.pos_iff _).2 hx
  have hunit : ∀ c : L', w'.valuation L' c = 1 → O.valuation (algebraMap L' K' c) = 1 := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have h1 : algebraMap L' K' c ∈ O := (hres c).2 hc.le
    have h2 : (algebraMap L' K' c)⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hres _).2 (by rw [map_inv₀, hc, inv_one])
    have h3 := (O.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at h3
    exact le_antisymm ((O.valuation_le_one_iff _).2 h1)
      ((inv_le_one₀ (hpos _ ((_root_.map_ne_zero _).2 hc0))).1 h3)
  have hw1 : ∀ z : L, w.valuation L z = 1 → w'.valuation L' (algebraMap L L' z) = 1 := by
    intro z hz
    have hlt : ¬ w'.valuation L' (algebraMap L L' z) < 1 := fun h => by
      have := (w448920 z).1 h
      rw [hz] at this
      exact lt_irrefl _ this
    have hlt' : ¬ w'.valuation L' (algebraMap L L' z⁻¹) < 1 := fun h => by
      have := (w448920 z⁻¹).1 h
      rw [map_inv₀, hz, inv_one] at this
      exact lt_irrefl _ this
    rw [map_inv₀, map_inv₀] at hlt'
    push_neg at hlt hlt'
    have hp : 0 < w'.valuation L' (algebraMap L L' z) := lt_of_lt_of_le zero_lt_one hlt
    exact le_antisymm ((one_le_inv₀ hp).1 hlt') hlt
  set P := algebraMap K K' (algebraMap L K π) with hP
  have hL : ∀ c : L, c ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' (algebraMap L K c)) = O.valuation P ^ m := by
    intro c hc
    obtain ⟨w282519, w845218⟩ := w.valuation_exists_uniformizer L
    have w254759 : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    have w601777 : w.valuation L π = WithZero.exp (-1 : ℤ) := by
      have hle : WithZero.exp (-1 : ℤ) ≤ w.valuation L π := w845218 ▸ w397038 w282519 (w845218 ▸ w254759)
      have w713276 : w.valuation L π ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
      have hlt := w237831
      rw [← WithZero.exp_log w713276] at hle hlt ⊢
      rw [← WithZero.exp_zero] at hlt
      have h1 := WithZero.exp_le_exp.1 hle
      have h2 := WithZero.exp_lt_exp.1 hlt
      congr 1
      omega
    have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
    set m := WithZero.log (w.valuation L c) with hm
    have hz : w.valuation L (c * π ^ m) = 1 := by
      rw [map_mul, map_zpow₀, w601777, ← WithZero.exp_log hc0, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← hm]
      simp
    have h1 := hunit _ (hw1 _ hz)
    rw [← hsq, map_mul, map_zpow₀, map_mul, map_zpow₀, map_mul, map_zpow₀] at h1
    exact ⟨-m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1⟩
  set T := algebraMap L' K' t with hT
  set τ := O.valuation T with hτ
  have w665134 : T ^ δ ! = P := by rw [hT, ← map_pow, ht, hP, hsq]
  have w747488 : τ ^ δ ! = O.valuation P := by rw [hτ, ← map_pow, w665134]
  have hP0 : P ≠ 0 := by simpa [hP] using w452736
  have w242314 : ∀ c : L', w'.valuation L' c < 1 → O.valuation (algebraMap L' K' c) < 1 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hres c).2 hc.le)) fun h1 => ?_
    have h2 : algebraMap L' K' c⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
    have h3 := (hres _).1 h2
    rw [map_inv₀] at h3
    exact absurd h3 (not_le.2 (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc0, hc⟩))
  have hP1 : O.valuation P < 1 := by
    rw [hP, hsq]
    exact w242314 _ ((w448920 π).2 w237831)
  have hN : 0 < δ ! := Nat.factorial_pos δ
  have w551961 : 0 < τ := by
    refine hpos _ fun h => hP0 ?_
    rw [← w665134, h, zero_pow hN.ne']
  have hτ1 : τ < 1 := by
    by_contra h
    push_neg at h
    exact absurd (w747488 ▸ one_le_pow₀ h) (not_le.2 hP1)
  have hinj : Function.Injective (τ ^ · : ℤ → O.ValueGroup) := (zpow_right_strictAnti₀ w551961 hτ1).injective
  have hK : ∀ y : K, y ≠ 0 → ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ m : ℤ,
      O.valuation (algebraMap K K' y) ^ k = τ ^ ((δ ! : ℤ) * m) := by
    intro y hy
    obtain ⟨k, w532320, w383500, c, hc0, w960916⟩ := hI _ K K' (algebraMap K K') O δ hfin w795580 y hy
    have w107972 : ∀ r ∈ Algebra.adjoin L (Set.range u), r ≠ 0 →
        ∃ m : ℤ, O.valuation (algebraMap K K' r) = O.valuation P ^ m := by
      intro r hr hr0
      rw [Algebra.adjoin_range_eq_range_aeval] at hr
      obtain ⟨Q, rfl⟩ := hr
      have w307765 : Q ≠ 0 := by
        rintro rfl
        simp at hr0
      have w428092 : algebraMap K K' (MvPolynomial.aeval u Q) =
          MvPolynomial.aeval (algebraMap K K' ∘ u) (MvPolynomial.map (algebraMap L L') Q) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
        exact congrArg (fun f => MvPolynomial.eval₂ f (algebraMap K K' ∘ u) Q) hcomp.1
      have w085620 : MvPolynomial.map (algebraMap L L') Q ≠ 0 := by
        simpa using (MvPolynomial.map_injective _ (algebraMap L L').injective).ne w307765
      obtain ⟨d, w579870, w672845⟩ := w148780 L' K' g (algebraMap K K' ∘ u) w' O w214339
        (fun q w190203 hq => (hrank q w190203 hq).2) _ w085620
      rw [MvPolynomial.coeff_map] at w579870 w672845
      rw [← hsq] at w672845
      have w364810 : Q.coeff d ≠ 0 := fun h => w579870 (by rw [h, map_zero])
      obtain ⟨m, hm⟩ := hL _ w364810
      refine ⟨m, ?_⟩
      change O.valuation (algebraMap K K' (MvPolynomial.aeval u Q)) = _
      rw [w428092, w672845, hm]
    have w395796 := c.2
    rw [IntermediateField.mem_adjoin_iff_div] at w395796
    obtain ⟨r, hr, s, hs, hrs⟩ := w395796
    have w697155 : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_div] at hrs
      exact w697155 hrs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [div_zero] at hrs
      exact w697155 hrs
    obtain ⟨m₁, hm₁⟩ := w107972 r hr hr0
    obtain ⟨m₂, hm₂⟩ := w107972 s hs hs0
    refine ⟨k, w532320, w383500, m₁ - m₂, ?_⟩
    rw [w960916, IntermediateField.algebraMap_apply, hrs, map_div₀, map_div₀, hm₁, hm₂, ← zpow_sub₀
      (ne_of_gt (hpos _ hP0)), ← w747488, ← zpow_natCast, ← zpow_mul]
  have hK' : ∀ y : K, y ≠ 0 → ∃ n : ℤ, O.valuation (algebraMap K K' y) = τ ^ n := by
    intro y hy
    obtain ⟨k, w532320, w383500, m, hm⟩ := hK y hy
    obtain ⟨j, hj⟩ := Nat.dvd_factorial w532320 w383500
    refine ⟨j * m, (pow_left_inj₀ zero_le' zero_le' w532320.ne').1 ?_⟩
    rw [hm, ← zpow_natCast, ← zpow_mul, hj]
    congr 1
    push_cast
    ring
  have w666827 : ∀ a b : ℤ, τ ^ a ≤ τ ^ b ↔ b ≤ a := fun a b => (zpow_right_strictAnti₀ w551961 hτ1).le_iff_ge
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ y : K, y ≠ 0 ∧ O.valuation (algebraMap K K' y) = τ ^ (d : ℤ) :=
    ⟨δ !, hN, algebraMap L K π, (_root_.map_ne_zero _).2 w452736, by rw [zpow_natCast, w747488]⟩
  set d := Nat.find hex with hd
  obtain ⟨w579870, ϖ, w845218, hϖ⟩ := Nat.find_spec hex
  have w157548 : ∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' y) = τ ^ ((d : ℤ) * m) := by
    intro y hy
    obtain ⟨n, hn⟩ := hK' y hy
    have w364810 : (d : ℤ) ≠ 0 := by exact_mod_cast w579870.ne'
    have hr : 0 ≤ n % d := Int.emod_nonneg _ w364810
    have hr' : n % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast w579870)
    have hnd : (d : ℤ) * (n / d) + n % d = n := by
      exact Int.mul_ediv_add_emod n d
    by_cases h0 : n % d = 0
    · refine ⟨n / d, ?_⟩
      rw [hn]
      congr 1
      linarith
    · exfalso
      have hz : O.valuation (algebraMap K K' (y / ϖ ^ (n / d))) = τ ^ (((n % d).toNat : ℕ) : ℤ) := by
        rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, hϖ, ← zpow_mul, ← zpow_sub₀ w551961.ne',
          Int.toNat_of_nonneg hr]
        congr 1
        linarith
      exact Nat.find_min hex (show (n % d).toNat < d by omega)
        ⟨by omega, _, div_ne_zero hy (zpow_ne_zero _ w845218), hz⟩
  obtain ⟨e, hde⟩ : d ∣ δ ! := by
    obtain ⟨m, hm⟩ := w157548 _ ((_root_.map_ne_zero (algebraMap L K)).2 w452736)
    rw [← w747488, ← zpow_natCast] at hm
    have h1 := hinj hm
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (d : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      have : (0 : ℤ) < δ ! := by exact_mod_cast hN
      omega
    exact ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h1⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at hde; exact absurd hde hN.ne'
    · exact h
  have w546011 : e ≤ δ := by
    obtain ⟨k, w532320, w383500, m, hm⟩ := hK ϖ w845218
    rw [hϖ, ← zpow_natCast, ← zpow_mul] at hm
    have h1 := hinj hm
    rw [hde] at h1
    push_cast at h1
    have h2 : (k : ℤ) = e * m := by
      have w364810 : (d : ℤ) ≠ 0 := by exact_mod_cast w579870.ne'
      apply mul_left_cancel₀ w364810
      linarith
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (e : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      omega
    have h3 : e ∣ k := ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h2⟩
    exact (Nat.le_of_dvd w532320 h3).trans w383500
  have w858579 : algebraMap K K' ϖ ≠ 0 := (_root_.map_ne_zero _).2 w845218
  set s := T ^ d / algebraMap K K' ϖ with hs
  have w361782 : algebraMap K K' ϖ * s = T ^ d := by
    rw [hs]
    field_simp
  set ε := algebraMap L K π / ϖ ^ e with hε
  have w671154 : s ^ e = algebraMap K K' ε := by
    rw [hs, div_pow, ← pow_mul, ← hde, w665134, hε, map_div₀, map_pow]
  have w316566 : O.valuation (algebraMap K K' ε) = 1 := by
    rw [hε, map_div₀, map_pow, map_div₀, map_pow, hϖ, zpow_natCast, ← pow_mul, ← hde, w747488]
    exact div_self (ne_of_gt (hpos _ hP0))
  have w273846 : (l : 𝓞 L') ∈ w'.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 w815067
    have h2 : w'.valuation L' (l : L') < 1 := by simpa using (w448920 (l : L)).2 h1
    simpa using (w'.valuation_lt_one_iff_mem (K := L') (l : 𝓞 L')).1 (by simpa using h2)
  have he1 : O.valuation (e : K') = 1 := by
    have hnot : (e : 𝓞 L') ∉ w'.asIdeal := by
      intro hmem
      have hcop : IsCoprime (e : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1
        ((Nat.Prime.coprime_iff_not_dvd hl).2 fun h => absurd (Nat.le_of_dvd he0 h) (by omega)))
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a : 𝓞 L') * e + b * l) ∈ w'.asIdeal :=
        w'.asIdeal.add_mem (w'.asIdeal.mul_mem_left _ hmem) (w'.asIdeal.mul_mem_left _ w273846)
      have h2 : ((a : 𝓞 L') * e + b * l) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L') hab
      rw [h2] at h1
      exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hw : w'.valuation L' (e : L') = 1 := by
      refine le_antisymm (by simpa using w'.valuation_le_one (K := L') (e : 𝓞 L')) ?_
      by_contra hlt
      push_neg at hlt
      exact hnot ((w'.valuation_lt_one_iff_mem (K := L') _).1 (by simpa using hlt))
    simpa using hunit _ hw
  have w783453 : O.valuation (algebraMap K K' ϖ) < 1 := by
    rw [hϖ, zpow_natCast]
    exact pow_lt_one₀ zero_le' hτ1 w579870.ne'
  have w016980 : ∀ c : K, O.valuation (algebraMap K K' c) < 1 →
      O.valuation (algebraMap K K' c) ≤ O.valuation (algebraMap K K' ϖ) := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    obtain ⟨m, hm⟩ := w157548 c hc0
    rw [hm, hϖ, w666827]
    rw [hm, ← zpow_zero τ, ← not_le, w666827, not_le] at hc
    have w110546 : (0 : ℤ) < d := by exact_mod_cast w579870
    have hm1 : 1 ≤ m := by
      have := pos_of_mul_pos_right hc w110546.le
      omega
    nlinarith
  have w075085 : ∀ y : K', y ≠ 0 → ∃ n : ℕ, O.valuation (algebraMap K K' ϖ) ^ n < O.valuation y := by
    intro y hy
    have w190203 : algebraMap L L' π ≠ 0 := (_root_.map_ne_zero _).2 w452736
    obtain ⟨k, hk⟩ := (hrank _ w190203 ((w448920 π).2 w237831)).1 y⁻¹
    have h1 := (O.valuation_le_one_iff _).2 hk
    rw [map_mul, map_inv₀, map_pow, ← hsq, mul_inv_le_iff₀ (hpos _ hy), one_mul, map_pow] at h1
    have h2 : O.valuation (algebraMap K K' ϖ) ^ e = O.valuation P := by
      rw [hϖ, zpow_natCast, ← pow_mul, ← hde, w747488]
    refine ⟨e * k + 1, ?_⟩
    rw [pow_succ, pow_mul, h2]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (hpos _ hP0) _) w783453) h1
  have hUs := hU K K' O s ε ϖ e w671154 w316566 he1 w783453 w016980 w075085
  have hxQ : ∀ x : K', ∃ Q : K[X], aeval T Q = x := by
    intro x
    have hint : IsIntegral K T := ⟨X ^ (δ !) - C (algebraMap L K π), monic_X_pow_sub_C _ hN.ne', by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, w665134]
      exact sub_self _⟩
    have hx : x ∈ IntermediateField.adjoin K {T} := hgen ▸ IntermediateField.mem_top
    have hx' : x ∈ (IntermediateField.adjoin K {T}).toSubalgebra := hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨Q, hQ⟩ := hx'
    exact ⟨Q, hQ⟩
  let H : K[X] → ℕ → K[X] := fun Q r =>
    ∑ j ∈ Q.support with j % d = r, C (Q.coeff j * ϖ ^ (j / d)) * X ^ (j / d)
  have w554030 : ∀ Q : K[X], aeval T Q = ∑ r ∈ Finset.range d, T ^ r * aeval s (H Q r) := by
    intro Q
    have w220495 : ∀ j, algebraMap K K' (Q.coeff j) * T ^ j =
        T ^ (j % d) * (algebraMap K K' (Q.coeff j * ϖ ^ (j / d)) * s ^ (j / d)) := by
      intro j
      have hj : T ^ j = T ^ (j % d) * (T ^ d) ^ (j / d) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [hj, ← w361782, map_mul, map_pow, mul_pow]
      ring
    calc aeval T Q = ∑ j ∈ Q.support, algebraMap K K' (Q.coeff j) * T ^ j := by
          rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
      _ = ∑ r ∈ Finset.range d, ∑ j ∈ Q.support with j % d = r, algebraMap K K' (Q.coeff j) * T ^ j :=
          (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.2 (Nat.mod_lt j w579870)) _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [H, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [w220495 j, (Finset.mem_filter.1 hj).2]
          simp only [map_mul, aeval_C, map_pow, aeval_X]
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  obtain ⟨Q, rfl⟩ := hxQ x
  rw [w554030 Q] at hx0 ⊢
  have hz : ∀ r, T ^ r * aeval s (H Q r) ≠ 0 →
      ∃ m : ℤ, O.valuation (T ^ r * aeval s (H Q r)) = τ ^ ((r : ℤ) + d * m) := by
    intro r hr
    have hr' : aeval s (H Q r) ≠ 0 := fun h => hr (by rw [h, mul_zero])
    obtain ⟨c, hc⟩ := hUs _ hr'
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact hr' hc
    obtain ⟨m, hm⟩ := w157548 c hc0
    exact ⟨m, by rw [map_mul, map_pow, hc, hm, ← zpow_natCast, ← zpow_add₀ w551961.ne']⟩
  obtain ⟨w575353, hr0, hmax⟩ := Finset.exists_max_image (Finset.range d)
    (fun r => O.valuation (T ^ r * aeval s (H Q r))) ⟨0, Finset.mem_range.2 w579870⟩
  have w333658 : T ^ w575353 * aeval s (H Q w575353) ≠ 0 := by
    intro h
    apply hx0
    refine Finset.sum_eq_zero fun r hr => ?_
    have := hmax r hr
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact this
  obtain ⟨m0, hm0⟩ := hz w575353 w333658
  refine ⟨t ^ ((w575353 : ℤ) + d * m0), ?_⟩
  rw [Valuation.map_sum_eq_of_lt _ hr0, hm0, map_zpow₀, map_zpow₀]
  intro r hr
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
  rcases eq_or_ne (T ^ r * aeval s (H Q r)) 0 with h | h
  · rw [h, map_zero]
    exact hpos _ w333658
  refine lt_of_le_of_ne (hmax r hr.1) fun heq => hr.2 ?_
  obtain ⟨m, hm⟩ := hz r h
  rw [hm, hm0] at heq
  have h1 := congrArg (· % (d : ℤ)) (hinj heq)
  simp only [Int.add_mul_emod_self_left] at h1
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr.1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr0)] at h1
  exact_mod_cast h1

public theorem w856516 : w535643 :=
  w026922 w190135 w445403 w629956

end w439130.w611278.w681870.w247410
