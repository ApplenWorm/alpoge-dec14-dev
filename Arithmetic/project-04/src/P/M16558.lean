import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M81519
import P.M11158
import P.M85954
import P.M13907
import P.M72940
import P.M45849
import P.M29177
import P.M59705
import P.M96382
import P.M60137
import P.M04305
import P.M14747

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w365125

open NumberField IsDedekindDomain

noncomputable section

section w273758

variable {E : Type} [Field E] [NumberField E]

open Classical in
def w420974 (w : HeightOneSpectrum (𝓞 E)) : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, if_false]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have w309749 : w.valuation E (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
      have hle := (w.valuation E).map_add x y
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      rcases le_total (w.valuation E x) (w.valuation E y) with h | h
      · rw [max_eq_right h] at hle
        have := (WithZero.log_le_log w309749 hvy).mpr hle
        have := min_le_right (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega
      · rw [max_eq_left h] at hle
        have := (WithZero.log_le_log w309749 hvx).mpr hle
        have := min_le_left (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      simp only [hx, hy, mul_eq_zero, or_self, if_false, map_mul, WithZero.log_mul hvx hvy]
      rw [← WithTop.coe_add]
      congr 1
      ring)

theorem w936041 (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    w420974 w x = (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ) := by
  simp [w420974, AddValuation.of_apply, hx]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem w141057 (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have w713276 : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hlo.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨⟨Q, hQ.isPrime, w713276⟩, hlo⟩

theorem w993901 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {x : F} (hx : x ≠ 0) :
    w420974 w (algebraMap F E x) =
      ((((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) * (-(WithZero.log (v.valuation F x))) : ℤ) :
        WithTop ℤ) := by
  rw [w936041 w ((map_ne_zero _).mpr hx), ← HeightOneSpectrum.valuation_liesOver E v w,
    WithZero.log_pow]
  congr 1
  simp

theorem w241587 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] : 0 < v.asIdeal.ramificationIdx' w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

end w273758

end

end w733392.F.w365125

namespace w733392.F.w365125

open w733392 w733392.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w862829 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : Core.w034681 v x =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((WithZero.log (v.valuation F x) : ℤ) : ℝ) := by
  have w573381 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv F v) x = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ w573381]
  have : (WithZero.unzero w573381).toAdd = WithZero.log (v.valuation F x) := by
    revert w573381
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this, Real.rpow_intCast]
  push_cast
  rfl

theorem w763939 (w522864 : w733392.C.w998768) (w074976 : w733392.C.w395851) (w438225 : w733392.C.w489925) (w837990 : V.w474257) (w034485 : w733392.F.w175882)
    {F L w742685 : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [DecidableEq L] [Field w742685] [CharZero w742685] [DecidableEq w742685] (φ : L →+* w742685) (ψ : F →+* w742685)
    (hψ : ∀ x, φ (algebraMap F L x) = ψ x)
    (w162387 : F) (h0 : w162387 ≠ 0) (h1 : w162387 ≠ 1) (lL : L) (w717807 : algebraMap F L w162387 = lL)
    (N : ℕ) (hN : 0 < N)
    (w177507 : (w651222 lL).toAffine.Point) (w762939 : addOrderOf w177507 = N)
    (m : (w651222 lL).toAffine.Point →+ (w651222 (φ lL)).toAffine.Point)
    (hm : Function.Injective m)
    (hms : ∀ (x y : L) (h : (w651222 lL).toAffine.Nonsingular x y),
        ∃ h' : (w651222 (φ lL)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h')
    (w547519 : ∀ n, n ∣ N → ∀ i, ∃ c : F, ψ c =
      (w962158 (φ lL) (AddSubgroup.zmultiples ((N / n) • m w177507))).coeff i)
    (v : HeightOneSpectrum (𝓞 F)) (w291978 : v.valuation F (2 * (N : F)) = 1)
    (w013595 : v.valuation F w162387 < 1) :
    ∃ α, α ∣ N ∧ ∃ γ : F, γ ≠ 0 ∧
      ψ γ = V.w868153 (φ lL) (AddSubgroup.zmultiples ((N / α) • m w177507)) ∧
      Core.w034681 v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
      v818239 γ ≤ 2 * v818239 w162387 + 20 * Real.log (2 * N) := by
  have w950038 : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have w308160 : lL ≠ 0 := by rw [← w717807]; exact (_root_.map_ne_zero _).mpr h0
  have w239942 : lL ≠ 1 := fun h => h1 (w950038 (by rw [w717807, h, map_one]))
  set w473844 := AddSubgroup.zmultiples w177507 with w686387
  have w269819 : Nat.card w473844 = N := by rw [w686387, Nat.card_zmultiples, w762939]
  have : Finite w473844 := Nat.finite_of_card_ne_zero (by omega)
  have w714284 : v121985 lL w473844 = N := w269819
  have w745533 : w473844.map m = AddSubgroup.zmultiples (m w177507) := by
    rw [w686387, AddMonoidHom.map_zmultiples]
  have w222079 : addOrderOf (m w177507) = N := by rw [addOrderOf_injective m hm w177507, w762939]
  set K0 : Subfield L := (algebraMap F L).fieldRange with hK0
  have w277168 : ∀ c : L, (∃ f : F, ψ f = φ c) → c ∈ K0 := by
    rintro c ⟨f, hf⟩
    refine ⟨f, φ.injective ?_⟩
    rw [hψ, hf]
  have w555518 : ∀ i, (w962158 lL w473844).coeff i ∈ K0 := by
    intro i
    apply w277168
    obtain ⟨c, hc⟩ := w547519 N dvd_rfl i
    refine ⟨c, ?_⟩
    rw [hc, Nat.div_self hN, one_smul, ← w745533, (w034485 L w742685 φ lL m hms w473844).2.2.1,
      Polynomial.coeff_map]
  obtain ⟨w, hw⟩ := w141057 (E := L) v
  set e := v.asIdeal.ramificationIdx' w.asIdeal with he
  have w022898 : 0 < e := w241587 v w
  have w010279 : v.valuation F w162387 ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have w410279 : WithZero.log (v.valuation F w162387) < 0 := by
    have := (WithZero.log_lt_log w010279 one_ne_zero).mpr w013595
    simpa using this
  set o : ℕ := (-(WithZero.log (v.valuation F w162387))).toNat with ho
  have w567568 : ((o : ℕ) : ℤ) = -(WithZero.log (v.valuation F w162387)) := by
    rw [ho, Int.toNat_of_nonneg (by omega)]
  have w866159 : 0 < o := by omega
  have hwl : w420974 w lL = ((((e * o : ℕ)) : ℤ) : WithTop ℤ) := by
    rw [← w717807, w993901 v w h0]
    congr 1
    push_cast
    rw [w567568]
  have w287166 : w420974 w (2 * (v121985 lL w473844 : L)) = 0 := by
    have h2 : (2 * (v121985 lL w473844 : L)) = algebraMap F L (2 * (N : F)) := by
      rw [w714284, map_mul, map_natCast, map_ofNat]
    have w376289 : (2 * (N : F)) ≠ 0 := by
      have : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_ne_zero two_ne_zero this
    rw [h2, w993901 v w w376289, w291978]
    simp
  have w157548 : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w420974 w x = (((e : ℤ) * k : ℤ) : WithTop ℤ) := by
    rintro x ⟨f, rfl⟩ hx
    have hf : f ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨_, w993901 v w hf⟩
  obtain ⟨C0, w599389, he0, hineq⟩ := w522864 L (w420974 w) lL w308160 w239942 w473844 K0 e (e * o) w287166 hwl
    (Nat.mul_pos w022898 w866159) ⟨w162387, w717807⟩ w555518 w157548
  have w772266 : C0 ≤ w473844 := fun T hT => ((w599389 T).mp hT).1
  have : Finite C0 := Finite.of_injective _ (AddSubgroup.inclusion_injective w772266)
  set α := Nat.card C0 with hα
  have w826049 : 0 < α := Nat.card_pos
  have w984848 : α ∣ N := w269819 ▸ AddSubgroup.card_dvd_of_le w772266
  have w729679 : N ≤ 4 * o * α ^ 2 := by
    rw [w714284] at hineq
    have : N * e ≤ (4 * o * α ^ 2) * e := by
      calc N * e ≤ 4 * (e * o) * α ^ 2 := hineq
        _ = (4 * o * α ^ 2) * e := by ring
    exact Nat.le_of_mul_le_mul_right this w022898
  have w555512 : C0.map m = AddSubgroup.zmultiples ((N / α) • m w177507) := by
    have hle : C0.map m ≤ AddSubgroup.zmultiples (m w177507) := w745533 ▸ AddSubgroup.map_mono w772266
    have := w858032 (m w177507) N w222079 hN (C0.map m) hle
    rwa [AddSubgroup.card_map_of_injective hm] at this
  have w974829 := w034485 L w742685 φ lL m hms C0
  have w171623 : ∀ i, (w962158 lL C0).coeff i ∈ K0 := by
    intro i
    apply w277168
    obtain ⟨c, hc⟩ := w547519 α w984848 i
    refine ⟨c, ?_⟩
    rw [hc, ← w555512, w974829.2.2.1, Polynomial.coeff_map]
  obtain ⟨γ, hγ⟩ := w074976 L lL w308160 w239942 C0 he0 K0 ⟨w162387, w717807⟩ w171623
  have w215744 := w438225 L (w420974 w) lL w308160 w239942 C0 (by
    intro T hT
    rcases ((w599389 T).mp hT.1).2 with h | h
    · exact absurd h hT.2
    · exact h)
  rw [hwl] at w215744
  have w528902 : γ ≠ 0 := by
    intro h
    rw [← hγ, h, map_zero, AddValuation.map_zero] at w215744
    exact WithTop.top_ne_coe (by rw [w215744]; rfl)
  rw [← hγ, w993901 v w w528902] at w215744
  have w786657 : v121985 lL C0 = α := rfl
  rw [w786657, ← WithTop.coe_nsmul, WithTop.coe_inj] at w215744
  have w107972 : -(WithZero.log (v.valuation F γ)) = (α * o : ℕ) := by
    have h3 : (e : ℤ) * (-(WithZero.log (v.valuation F γ))) = (e : ℤ) * ((α * o : ℕ) : ℤ) := by
      rw [w215744]; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast w022898.ne') h3
  refine ⟨α, w984848, γ, w528902, ?_, ?_, ?_⟩
  · rw [← hψ, hγ, ← w974829.2.2.2, w555512]
  · rw [w862829 v w528902]
    have w606045 : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    apply Real.rpow_le_rpow_of_exponent_le w606045
    have w463900 : ((WithZero.log (v.valuation F γ) : ℤ) : ℝ) = -((α * o : ℕ) : ℝ) := by
      have : WithZero.log (v.valuation F γ) = -((α * o : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [w463900, neg_le_neg_iff]
    have hsq : Real.sqrt N ≤ 2 * ((α * o : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) ≤ 4 * o * α ^ 2 := by exact_mod_cast w729679
      have w122121 : (1 : ℝ) ≤ o := by exact_mod_cast w866159
      push_cast
      nlinarith
    linarith
  · have hh := w837990 L lL w308160 w239942 C0 he0
    have hlh : v818239 lL = v818239 w162387 := by rw [← w717807]; exact w733392.G.w223337 F L _ w162387
    rw [← hγ, w733392.G.w223337 F L (algebraMap F L), hlh] at hh
    refine le_trans hh ?_
    have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast w826049
    have w087338 : (α : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN w984848
    have : Real.log (2 * (v121985 lL C0 : ℝ)) ≤ Real.log (2 * N) := by
      rw [w786657]; exact Real.log_le_log (by positivity) (by linarith)
    linarith

end

end w733392.F.w365125

namespace w733392.F.w365125

open w733392 w733392.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w173371 {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 0 := by
  have w739633 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  exact div_ne_zero w739633 (w405141 fr)

theorem w359357 {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 1 := by
  intro h
  have h1 := w405141 fr
  have h2 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem w676534 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.w034681 v x = 1) : v.valuation F x = 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  apply hs.injective
  rw [map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x = 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem w187585 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.w034681 v x < 1) : v.valuation F x < 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hs.lt_iff_lt, map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x < 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem w414670 (w620509 : w733392.F.w750224) (w381919 : w733392.C.w950737) (w598806 : w733392.C.w405579) (w869413 : w586409)
    (w522864 : w733392.C.w998768) (w074976 : w733392.C.w395851) (w438225 : w733392.C.w489925) (w837990 : V.w474257) (w034485 : w733392.F.w175882)
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : w300491 W) (hS : w192698 W N T) (fr : Frame W) (fr' : Frame W)
    (w511102 : fr' ∈ ({fr, fr.w081232, fr.w273695} : Set (Frame W)))
    (v : HeightOneSpectrum (𝓞 (w646443 W))) (w287166 : Core.w034681 v (2 * (N : w646443 W)) = 1)
    (w605702 : Core.w034681 v fr'.w467429 < 1) :
    ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.w868153 fr'.lam (fr'.w915899 N T α) ∈ w646443 W,
      V.w868153 fr'.lam (fr'.w915899 N T α) ≠ 0 ∧
      Core.w034681 v (⟨V.w868153 fr'.lam (fr'.w915899 N T α), hγ⟩ : w646443 W) ≤
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
        v818239 (V.w868153 fr'.lam (fr'.w915899 N T α)) ≤ 2 * v818239 fr'.lam + 20 * Real.log (2 * N) := by
  obtain ⟨hNF, _, hsub, hfr⟩ := w620509 K W N T hS fr
  obtain ⟨hl, w177507, w005001, hx, hy⟩ := hfr fr' w511102
  let _ : NumberField (w925012 fr T) := hNF
  let ι : w646443 W →+* w925012 fr T :=
    (algebraMap (w646443 W) (AlgebraicClosure K)).codRestrict (w925012 fr T) (fun x => hsub x x.2)
  let _ : Algebra (w646443 W) (w925012 fr T) := ι.toAlgebra
  let φ : w925012 fr T →+* AlgebraicClosure K := algebraMap (w925012 fr T) (AlgebraicClosure K)
  let ψ : w646443 W →+* AlgebraicClosure K := algebraMap (w646443 W) (AlgebraicClosure K)
  have hψ : ∀ x, φ (algebraMap (w646443 W) (w925012 fr T) x) = ψ x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; exact IntermediateField.algebraMap_apply (w925012 fr T) (ι x)
  have hN : 0 < N := hS.1
  have w081924 : ∀ P Q : w300491 W, fr'.v749107 (P + Q) = fr'.v749107 P + fr'.v749107 Q := (w598806 K W fr').2.1
  let w143953 : w300491 W →+ (w651222 fr'.lam).toAffine.Point := AddMonoidHom.mk' fr'.v749107 w081924
  have w078396 : Function.Injective fr'.v749107 := (w598806 K W fr').2.2.1
  have w827265 : addOrderOf (fr'.v749107 T) = N := by
    have := addOrderOf_injective w143953 w078396 T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := w381919 (w925012 fr T) (AlgebraicClosure K) φ ⟨fr'.lam, hl⟩
  have w459353 : m w177507 = fr'.v749107 T := by
    have w222079 : addOrderOf (m w177507) = N := by rw [addOrderOf_injective m hm w177507, w005001]
    revert hx hy w222079
    rcases w177507 with _ | ⟨x, y, hxy⟩
    · intro _ _ w222079
      change addOrderOf (m 0) = N at w222079
      change m 0 = fr'.v749107 T
      rw [map_zero] at w222079 ⊢
      have hN1 : N = 1 := by rw [← w222079, addOrderOf_zero]
      rw [hN1] at w827265
      exact (AddMonoid.addOrderOf_eq_one_iff.mp w827265).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy w827265
      rcases fr'.v749107 T with _ | ⟨x', y', hxy'⟩
      · intro w827265 _ _
        exfalso
        change addOrderOf (0 : (w651222 fr'.lam).toAffine.Point) = N at w827265
        rw [addOrderOf_zero] at w827265
        rw [← w827265] at w005001
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp w005001)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  have w177481 : ∀ n, fr'.w915899 N T n = AddSubgroup.zmultiples ((N / n) • m w177507) := by
    intro n
    rw [w459353]
    show AddSubgroup.zmultiples (fr'.v749107 ((N / n) • T)) = _
    rw [show fr'.v749107 ((N / n) • T) = w143953 ((N / n) • T) from rfl, map_nsmul]
    rfl
  have w547519 : ∀ n, n ∣ N → ∀ i, ∃ c : w646443 W, ψ c =
      (w962158 (φ ⟨fr'.lam, hl⟩) (AddSubgroup.zmultiples ((N / n) • m w177507))).coeff i := by
    intro n hn i
    have := w869413 K W N T hS fr' n hn i
    rw [w177481 n] at this
    exact ⟨⟨_, this⟩, rfl⟩
  have w717807 : algebraMap (w646443 W) (w925012 fr T) fr'.w467429 = ⟨fr'.lam, hl⟩ := Subtype.ext rfl
  have h0 : fr'.w467429 ≠ 0 := fun h => w173371 fr' (congrArg Subtype.val h)
  have h1 : fr'.w467429 ≠ 1 := fun h => w359357 fr' (congrArg Subtype.val h)
  obtain ⟨α, w984848, γ, w528902, w547616, habs, hh⟩ := w763939 w522864 w074976 w438225 w837990 w034485 φ ψ hψ
    fr'.w467429 h0 h1 ⟨fr'.lam, hl⟩ w717807 N hN w177507 w005001 m hm hms w547519 v
    (w676534 v w287166) (w187585 v w605702)
  have w152636 : V.w868153 fr'.lam (fr'.w915899 N T α) = ψ γ := by rw [w177481 α, w547616]; rfl
  have hmem : V.w868153 fr'.lam (fr'.w915899 N T α) ∈ w646443 W := by rw [w152636]; exact γ.2
  refine ⟨α, w984848, hmem, ?_, ?_, ?_⟩
  · rw [w152636]; exact (_root_.map_ne_zero ψ).mpr w528902
  · have : (⟨V.w868153 fr'.lam (fr'.w915899 N T α), hmem⟩ : w646443 W) = γ := Subtype.ext w152636
    rw [this]; exact habs
  · rw [w152636, w733392.G.w223337 (w646443 W) (AlgebraicClosure K) ψ, ← w229702]
    exact hh

end

end w733392.F.w365125

namespace w733392.F

open w733392 NumberField IsDedekindDomain

theorem w091727 (w620509 : w750224) (w034485 : w175882) : w366484 := by
  intro K _ _ W _ N T hS fr fr' w511102 v h2 hl
  obtain ⟨α, w984848, hγ, w528902, habs, hh⟩ := w365125.w414670 w620509 w733392.C.w082847 w733392.C.w998465
    w733392.F.w888411 w733392.C.w741249 w733392.C.w097859 w733392.C.w665541 w733392.V.w744389 w034485
    K W N T hS fr fr' w511102 v h2 hl
  exact ⟨α, w984848, w528902, hγ, habs, hh⟩

theorem w647006 : w240865 := by
  intro w101332 _ _ _ _ _ _ _
  refine w365125.w816289 (w365125.w146229 ?_)
  intro K _ _ W _ N T hS fr v h2 hl
  obtain ⟨α, w984848, w528902, hγ, habs, hh⟩ := w101332 K W N T hS fr fr (Set.mem_insert _ _) v h2 hl
  exact ⟨α, w984848, hγ, w528902, habs, hh⟩

theorem w913306 (w620509 : w750224) (w034485 : w175882) : w096868 :=
  w365125.w816289 (w365125.w146229 (fun K _ _ W _ N T hS fr v h2 hl =>
    w365125.w414670 w620509 w733392.C.w082847 w733392.C.w998465 w733392.F.w888411
      w733392.C.w741249 w733392.C.w097859 w733392.C.w665541 w733392.V.w744389 w034485
      K W N T hS fr fr (Set.mem_insert _ _) v h2 hl))

end w733392.F
