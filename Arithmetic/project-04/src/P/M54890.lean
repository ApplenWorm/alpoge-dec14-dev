module
public import P.M74179
public import P.M64679
public import P.M68309
public import P.M74337

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma w788495 {y : L} (hy : w698702 P y < 0) :
    1 < P.valuation L y := by
  by_contra h
  rw [not_lt] at h
  by_cases h0 : P.valuation L y = 0
  · simp [w698702, h0] at hy
  · have h1 : WithZero.log (P.valuation L y) ≤ 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_le_log h0 one_ne_zero).2 h
    unfold w698702 at hy
    omega

open Classical in
private lemma w395138 (hW : w136318 (P.valuation L) W) {S : W.toAffine.Point}
    (hS : w419911 (P.valuation L) S) (n : ℕ) :
    w419911 (P.valuation L) (n • S) := by
  have h0 : w419911 (P.valuation L) (0 : W.toAffine.Point) := Or.inl rfl
  have hneg : w419911 (P.valuation L) (-S) := by
    simpa using w419911.v121055 hW h0 hS
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [succ_nsmul]
    simpa using w419911.v121055 hW ih hneg

private lemma w647117 (c : Option (ZMod p)) {m : ZMod p} (hm : m ≠ 0) :
    m • w939541 p c ≠ 0 := by
  refine smul_ne_zero hm fun h => ?_
  cases c with
  | none => simpa [w939541] using congrFun h 1
  | some t => simpa [w939541] using congrFun h 0

private lemma w372487 {k : ℕ} (hk : k ∈ Finset.Ico 1 p) : (k : ZMod p) ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hk.2

theorem w939283 (hD : w939033 p v P u W e ρ)
    (h : ∀ σ ∈ w591027 F P, σ u = u → ∀ a, σ ((e a).xRep 0) = (e a).xRep 0) :
    (p : ℤ) ≤ 24 * w698702 v (p : F) + 1 := by
  classical
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  set H := w591027 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u
  have w740734 : 0 < Nat.card H := Nat.card_pos
  have w255548 : 0 < Nat.card (w591027 F P) := Nat.card_pos
  have w866159 := hD.w096277
  obtain ⟨c0, hc0⟩ : ∃ c, w698702 v (ρ c) < 0 := by
    by_contra hn
    push Not at hn
    have hs := Finset.sum_nonneg (s := Finset.univ) fun c _ => hn c
    rw [hD.w033390] at hs
    omega
  have w800715 : -12 * w698702 v (p : F) ≤ w698702 v (ρ c0) := by
    rw [← hD.w033390, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
    have hs : ∑ c ∈ Finset.univ.erase c0, w698702 v (ρ c) ≤ 0 :=
      Finset.sum_nonpos fun c _ => hD.w920478 c
    omega
  set g := w939541 p c0
  have w502249 : w698702 P (w546650 W p (e g)) = Nat.card (w591027 F P) * w698702 v (ρ c0) := by
    rw [← hD.ratio, hD.w134930]
  have w730986 : w698702 P (w546650 W p (e g)) < 0 := by
    rw [w502249]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast w255548) hc0
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ Finset.Ico 1 p, 1 < P.valuation L ((k • e g).xRep 0) := by
    by_contra hn
    push Not at hn
    exact (w718857 hD.good hn).not_gt (w788495 w730986)
  have w532320 := w372487 hk
  have w264725 : ∀ m ∈ Finset.Ico 1 p, 1 < P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hm0 := w372487 hm
    have hmul : m • e g = ((m : ZMod p) / k).val • (k • e g) := by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ← Nat.cast_smul_eq_nsmul (ZMod p) (_ * _), Nat.cast_mul, ZMod.natCast_zmod_val,
        div_mul_cancel₀ _ w532320]
    rcases w395138 hD.good (Or.inr hkx) ((m : ZMod p) / k).val with h0 | h1
    · rw [← hmul, ← map_nsmul, ← map_zero e] at h0
      exact absurd (hD.injective h0) (by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact w647117 c0 hm0)
    · rwa [hmul]
  have w354342 : ∀ m ∈ Finset.Ico 1 p,
      WithZero.exp (Nat.card H : ℤ) ≤ P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hdvd : (Nat.card H : ℤ) ∣ w698702 P ((m • e g).xRep 0) := by
      refine w188845 P H inf_le_left fun σ hσ => ?_
      have w831213 : σ u = u := MulAction.mem_stabilizer_iff.1 hσ.2
      rw [← map_nsmul]
      exact h σ hσ.1 w831213 _
    have hneg := w264725 m hm
    have h0 : P.valuation L ((m • e g).xRep 0) ≠ 0 := ne_of_gt (zero_lt_one.trans hneg)
    have hlt : 0 < WithZero.log (P.valuation L ((m • e g).xRep 0)) := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log one_ne_zero h0).2 hneg
    rw [← WithZero.le_log_iff_exp_le h0]
    obtain ⟨q, hq⟩ := hdvd
    unfold w698702 at hq
    have w190203 : q < 0 := by nlinarith
    nlinarith
  have w728137 := Finset.prod_le_prod fun m hm => pow_le_pow_left' (w354342 m hm) 6
  rw [← w523735 hD.good w264725, Finset.prod_const, Nat.card_Ico, ← pow_mul,
    ← WithZero.exp_nsmul] at w728137
  have w463900 := WithZero.le_log_of_exp_le w728137
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp1] at w463900
  push_cast at w463900
  have w472461 : w698702 P (w546650 W p (e g)) ≤ -(6 * ((p : ℤ) - 1) * Nat.card H) := by
    unfold w698702
    linarith
  rw [w502249] at w472461
  have hcard : (Nat.card (w591027 F P) : ℤ) ≤ 12 * Nat.card H := by exact_mod_cast hD.card_le
  have hI0 : (0 : ℤ) ≤ Nat.card (w591027 F P) := by positivity
  have w152520 : (0 : ℤ) < Nat.card H := by exact_mod_cast w740734
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonneg hI0 (show 0 ≤ w698702 v (ρ c0) + 12 * w698702 v (p : F) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ 12 * Nat.card H - Nat.card (w591027 F P) by linarith) w866159.le,
    mul_pos w152520 (show (0 : ℤ) < p - 1 - 24 * w698702 v (p : F) by linarith)]

end w387988
