import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w228319
open Polynomial IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def v831783 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : RatFunc k ≃ₐ[k] L :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((equivOfEq htop).trans topEquiv)

theorem w367916 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    v831783 t ht htop RatFunc.X = t := by
  simp [v831783, RatFunc.algEquivOfTranscendental_X]

theorem w783761 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (q : k[X]) :
    v831783 t ht htop (algebraMap k[X] (RatFunc k) q) = aeval t q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := (Polynomial.aeval_algHom_apply (v831783 t ht htop).toAlgHom RatFunc.X q).symm
  simpa [w367916] using h

theorem w765690 {t : L} (ht : Transcendental k t) {q : k[X]} (hq : q ≠ 0) :
    aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩

def w003700 (t : L) : TrivSqZeroExt L L := TrivSqZeroExt.inl t + TrivSqZeroExt.inr t

theorem w975794 (t : L) (q : k[X]) : (aeval (w003700 t) q).fst = aeval t q := by
  have h := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom k L L) (w003700 t) q
  simpa [w003700] using h.symm

theorem w193148 {t : L} (ht : Transcendental k t) (y : nonZeroDivisors k[X]) :
    IsUnit (aeval (w003700 t) (y : k[X])) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, w975794, isUnit_iff_ne_zero]
  exact w765690 ht (nonZeroDivisors.coe_ne_zero y)

def v034202 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : L →ₐ[k] TrivSqZeroExt L L :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (w193148 ht)).comp (v831783 t ht htop).symm.toAlgHom

theorem w092908 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (x : L) :
    (v034202 t ht htop x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k L L).comp (IsLocalization.liftAlgHom
      (M := nonZeroDivisors k[X]) (S := RatFunc k) (w193148 ht)) =
      (v831783 t ht htop).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors k[X])
    apply Polynomial.algHom_ext
    change (IsLocalization.lift (w193148 ht) (algebraMap k[X] (RatFunc k) X)).fst =
      v831783 t ht htop (algebraMap k[X] (RatFunc k) X)
    rw [IsLocalization.lift_eq, w783761]
    exact w975794 (k := k) t X
  have h2 := congrArg (fun φ : RatFunc k →ₐ[k] L => φ ((v831783 t ht htop).symm x)) h
  simpa [v034202] using h2

theorem w495628 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    v034202 t ht htop t = w003700 t := by
  have h : (v831783 t ht htop).symm t = algebraMap k[X] (RatFunc k) X := by
    rw [AlgEquiv.symm_apply_eq, w783761, aeval_X]
  change IsLocalization.lift (w193148 ht) ((v831783 t ht htop).symm t) = _
  rw [h, IsLocalization.lift_eq]
  exact aeval_X _

def w107538 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : Derivation k L L :=
  Derivation.mk' (((TrivSqZeroExt.sndHom L L).restrictScalars k).comp
    (v034202 t ht htop).toLinearMap) (by
      intro a b
      simp [TrivSqZeroExt.snd_mul, w092908, mul_comm])

theorem w970561 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : w107538 t ht htop t = t := by
  simp [w107538, w495628, w003700]

end w228319

namespace w228319
open Polynomial IntermediateField w439130.w469703 w439130.w057554

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem w383039 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, not_false_eq_true, dif_neg, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem w153852 {u : Valuation L Γ} (hu : w877358 k u) {c : k} (hc : c ≠ 0) :
    u (algebraMap k L c) = 1 :=
  w383039 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem w543429 {u : Valuation L Γ} (hu : w877358 k u) (c : k) :
    u (algebraMap k L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (w153852 hu hc).le

theorem w553654 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) (q : k[X]) : u (aeval z q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hk _) (pow_le_one' hz i)

theorem w150279 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : 1 ≤ u z) {q : k[X]} {m : ℕ} (hq : q.natDegree ≤ m) :
    u (aeval z q) ≤ u z ^ m := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  calc u (algebraMap k L (q.coeff i)) * u z ^ i ≤ 1 * u z ^ m :=
        mul_le_mul' (hk _) (pow_le_pow_right₀ hz (by omega))
    _ = u z ^ m := one_mul _

theorem w367366 {u : Valuation L Γ} (hu : w877358 k u) {z : L} (hz : 1 < u z)
    {q : k[X]} (hq : q ≠ 0) : u (aeval z q) = u z ^ q.natDegree := by
  have hk := w543429 (k := k) hu
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have htop : u (aeval z (C q.leadingCoeff * X ^ q.natDegree)) = u z ^ q.natDegree := by
    rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, w153852 hu hlc, one_mul]
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · rw [← htop, ← eraseLead_add_C_mul_X_pow q]
    rw [eraseLead_natDegree_lt_or_eraseLead_eq_zero q |>.resolve_left (by omega)]
    simp [h]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow q]
    rw [map_add, u.map_add_eq_of_lt_right, htop]
    rw [htop]
    calc u (aeval z q.eraseLead) ≤ u z ^ (q.natDegree - 1) :=
          w150279 hk hz.le (eraseLead_natDegree_le q)
      _ < u z ^ q.natDegree := pow_lt_pow_right₀ hz (by omega)

theorem w986434 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) {a b : k[X]} (hab : IsCoprime a b)
    (hle : u (aeval z a) ≤ u (aeval z b)) : u (aeval z b) = 1 := by
  obtain ⟨r, s, h⟩ := hab
  have h1 : aeval z r * aeval z a + aeval z s * aeval z b = 1 := by
    simpa using congrArg (aeval z) h
  refine le_antisymm (w553654 hk hz b) ?_
  by_contra hlt
  push_neg at hlt
  have : u (1 : L) < 1 := by
    rw [← h1]
    refine lt_of_le_of_lt (u.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w553654 hk hz r))
        (lt_of_le_of_lt hle hlt)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w553654 hk hz s)) hlt
  simp at this

end w228319

namespace w228319
open Polynomial IntermediateField w439130.w469703 w439130.w057554

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem rep {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) (g : L) :
    ∃ a b : k[X], IsCoprime a b ∧ b ≠ 0 ∧ g = aeval z a / aeval z b := by
  have hg : g ∈ k⟮z⟯ := by rw [htop]; trivial
  set r := (RatFunc.algEquivOfTranscendental z hz).symm ⟨g, hg⟩
  refine ⟨r.num, r.denom, RatFunc.isCoprime_num_denom _, RatFunc.denom_ne_zero _, ?_⟩
  rw [← RatFunc.algEquivOfTranscendental_apply z hz, AlgEquiv.apply_symm_apply]

theorem w489512 {p : k[X]} (h : p ∣ derivative p) : derivative p = 0 := by
  by_contra w713276
  have h1 := natDegree_le_of_dvd h w713276
  have h2 : p.natDegree ≠ 0 := by
    intro h0
    exact w713276 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  exact absurd (natDegree_derivative_lt h2) (not_lt.mpr h1)

theorem w283391 (D : Derivation k L L) {u : Valuation L Γ}
    (hk : ∀ c : k, u (algebraMap k L c) ≤ 1) {z : L} (hzt : Transcendental k z)
    (w886603 : k⟮z⟯ = ⊤) (hz : u z ≤ 1) (g : L) (hg : u g ≤ 1) : u (D g) ≤ u (D z) := by
  obtain ⟨a, b, hab, hb, rfl⟩ := rep hzt w886603 g
  have w055743 : aeval z b ≠ 0 := w765690 hzt hb
  have hle : u (aeval z a) ≤ u (aeval z b) := by
    have e : aeval z a = (aeval z a / aeval z b) * aeval z b := by field_simp
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hg
  have hb1 := w986434 hk hz hab hle
  have w350689 : u (aeval z a) ≤ 1 := hb1 ▸ hle
  rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [smul_eq_mul]
  rw [map_mul, map_pow, map_inv₀, hb1, inv_one, one_pow, one_mul]
  refine le_trans (u.map_sub _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, hb1, one_mul]
    exact mul_le_of_le_one_left' (w553654 hk hz _)
  · rw [map_mul, map_mul]
    calc u (aeval z a) * (u (aeval z (derivative b)) * u (D z)) ≤ 1 * (1 * u (D z)) :=
          mul_le_mul' w350689 (mul_le_mul' (w553654 hk hz _) le_rfl)
      _ = u (D z) := by rw [one_mul, one_mul]

def w001460 : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex (0, n)
  map_zero' := rfl
  map_add' a b := by
    apply ofLex.injective
    ext <;> simp

def v759745 : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative w001460)

theorem w698362 : StrictMono v759745 := by
  apply WithZero.map'_strictMono
  intro x y h
  change toLex ((0 : ℝ), Multiplicative.toAdd x) < toLex (0, Multiplicative.toAdd y)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem w172264 (y : WithZero (Multiplicative ℤ)) : w553964 (v759745 y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [w553964, v759745]
  | coe n => simp [w553964, v759745, w001460] <;> rfl

theorem w718779 {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) {π : k[X]}
    (hπ : Irreducible π) : ∃ u : Valuation L Γ, w877358 k u ∧ (∀ q : k[X], u (aeval z q) ≤ 1) ∧
      u (aeval z π) < 1 ∧ ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
  let v : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime,
      by simpa using hπ.ne_zero⟩
  let u : Valuation L Γ := ((v.valuation (RatFunc k)).comap
    (v831783 z hz htop).symm.toAlgHom.toRingHom).map v759745 w698362.monotone
  have w107972 : ∀ q, u (aeval z q) = v759745 (v.intValuation q) := by
    intro q
    have h : (v831783 z hz htop).symm (aeval z q) = algebraMap k[X] (RatFunc k) q := by
      rw [AlgEquiv.symm_apply_eq, w783761]
    simp only [u, Valuation.map_apply, Valuation.comap_apply]
    erw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hcop : ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
    intro q hq
    rw [w107972, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr, map_one]
    intro hmem
    exact hπ.not_isUnit (hq.isUnit_of_dvd' (Ideal.mem_span_singleton.mp hmem) dvd_rfl)
  refine ⟨u, ⟨fun g => ?_, fun c => ?_⟩, fun q => ?_, ?_, hcop⟩
  · simp only [u, Valuation.map_apply]
    exact w172264 _
  · by_cases hc : c = 0
    · simp [hc, w875373]
    · have h := hcop (C c) ⟨C c⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc]⟩
      rw [aeval_C] at h
      rw [h]
      simp [w875373] <;> rfl
  · rw [w107972, ← map_one v759745]
    exact w698362.monotone (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _)
  · rw [w107972, ← map_one v759745]
    apply w698362
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self π

end w228319

namespace w228319
open Polynomial IntermediateField w439130.w469703 w439130.w057554

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem w273055 {t : L} (hc : w030724 k L) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t := by
  intro halg
  obtain ⟨⟨s, hs, _⟩, hk⟩ := hc
  obtain ⟨c, hc⟩ := hk t halg
  have hbot : k⟮t⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have w718680 : s ∈ (⊥ : IntermediateField k L) := by rw [← hbot, htop]; trivial
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp w718680
  exact hs (hc' ▸ isAlgebraic_algebraMap c')

theorem w604854 {t : L} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t⁻¹ ∧ k⟮t⁻¹⟯ = ⊤ := by
  refine ⟨fun h => ht (IsAlgebraic.inv_iff.mp h), ?_⟩
  rw [eq_top_iff, ← htop, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem v044035 (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L)
    (hc : w030724 k L) (htop : k⟮t⟯ = ⊤) : ∃ (D : Derivation k L L) (u : Valuation L Γ),
      v078632 D ∧ w877358 k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1 := by
  have ht := w273055 hc htop
  have w846707 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨hs, hstop⟩ := w604854 ht htop
  set D := w107538 t ht htop with hD
  have w378312 : D t = t := w970561 t ht htop
  have hDs : D t⁻¹ = -t⁻¹ := by
    rw [Derivation.leibniz_inv, w378312, smul_eq_mul]
    field_simp
  obtain ⟨u0, hu0, -, w523595, -⟩ := w718779 ht htop irreducible_X
  rw [aeval_X] at w523595
  refine ⟨D, u0, ⟨?_, ?_, ?_⟩, hu0, fun g hg => ?_⟩
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have w055743 := w765690 ht hb
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, w378312] at hg
    simp only [smul_eq_mul] at hg
    have h0 : (aeval t b * aeval t (derivative a) - aeval t a * aeval t (derivative b)) * t
        = 0 := by
      rcases mul_eq_zero.mp hg with h | h
      · simp [w055743] at h
      · linear_combination h
    have h1 : aeval t (b * derivative a - a * derivative b) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact (mul_eq_zero.mp h0).resolve_right w846707
    have h2 : b * derivative a - a * derivative b = 0 := by
      by_contra w713276
      exact w765690 ht w713276 h1
    have hda : derivative a = 0 := w489512
      (hab.dvd_of_dvd_mul_left ⟨derivative b, by linear_combination h2⟩)
    have hdb : derivative b = 0 := w489512
      (hab.symm.dvd_of_dvd_mul_left ⟨derivative a, by linear_combination -h2⟩)
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hda),
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hdb)]
    exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
  · intro u hu g hg
    have hk := w543429 (k := k) hu
    rcases le_or_gt (u t) 1 with h | h
    · have h' := w283391 D hk ht htop h g hg
      rw [w378312] at h'
      exact le_trans h' h
    · have hs1 : u t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h.le
      have h' := w283391 D hk hs hstop hs1 g hg
      rw [hDs, Valuation.map_neg] at h'
      exact le_trans h' hs1
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have w055743 := w765690 ht hb
    have e : aeval t a = (aeval t a / aeval t b) * aeval t b := by field_simp
    by_cases w700477 : b.natDegree = 0
    · by_cases w437290 : a.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero w437290, eq_C_of_natDegree_eq_zero w700477]
        exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
      · exfalso
        obtain ⟨u, hu, -, hus, -⟩ := w718779 hs hstop irreducible_X
        rw [aeval_X] at hus
        have hut : 1 < u t := by
          by_contra hle
          push_neg at hle
          have h3 : u (t * t⁻¹) < 1 := by
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hus
          simp [w846707] at h3
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp at w437290
        have hua := w367366 hu hut ha0
        have hb1 : b.coeff 0 ≠ 0 := fun h3 => hb (by rw [eq_C_of_natDegree_eq_zero w700477, h3, C_0])
        have w108786 : u (aeval t b) = 1 := by
          rw [eq_C_of_natDegree_eq_zero w700477, aeval_C]
          exact w153852 hu hb1
        have h4 : u (aeval t a) ≤ 1 := by
          rw [e, map_mul, w108786, mul_one]
          exact hg u hu
        rw [hua] at h4
        exact absurd h4 (not_le.mpr (one_lt_pow₀ hut w437290))
    · exfalso
      have hbu : ¬ IsUnit b := fun h3 => w700477 (natDegree_eq_zero_of_isUnit h3)
      obtain ⟨π, hπ, w146873⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
      obtain ⟨u, hu, hle, w237831, hcop⟩ := w718779 ht htop hπ
      have hua : u (aeval t a) = 1 := hcop a (hab.of_isCoprime_of_dvd_right w146873)
      have w108786 : u (aeval t b) < 1 := by
        obtain ⟨c, hc⟩ := w146873
        rw [hc, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle c)) w237831
      have h1 : u (aeval t a) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg u hu)) w108786
      rw [hua] at h1
      exact lt_irrefl _ h1
  · have hk := w543429 (k := k) hu0
    have h' := w283391 D hk ht htop w523595.le g hg
    rw [w378312] at h'
    exact lt_of_le_of_lt h' w523595

end w228319

theorem w228319 : w216856 := by
  intro k L _ _ _ _ t hc htop
  exact w439130.w376741.w228319.v044035 k L t hc htop

end w439130.w376741
