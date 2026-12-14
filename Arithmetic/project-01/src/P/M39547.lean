import Mathlib
import P.M28223
import P.M45796
import P.M68368
import P.M47083
import P.M74505

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace w733392.G.w561780

open NumberField IsDedekindDomain WithZeroMulInt

noncomputable section

theorem w990767 {b b' : NNReal} (h : b = b') (hb : b ≠ 0) (hb' : b' ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hb m = toNNReal hb' m := by
  subst h; rfl

theorem w886583 {b : NNReal} (hb : b ≠ 0) {f : ℕ} (hf : f ≠ 0) (hbf : b ^ f ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hbf m = toNNReal hb m ^ f := by
  by_cases hm : m = 0
  · rw [toNNReal_pos_apply hbf hm, toNNReal_pos_apply hb hm, zero_pow hf]
  · rw [toNNReal_neg_apply hbf hm, toNNReal_neg_apply hb hm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]

section w779031

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem w506747 (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] :
    0 < v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal ∧
    (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg' w.asIdeal ∧
    ∀ x : E, Core.w034681 w (algebraMap E F x) =
      Core.w034681 v x ^ (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg' w.asIdeal :=
    Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  have hf : v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 := by
    intro h0
    have h1 := HeightOneSpectrum.one_lt_absNorm w
    rw [hN, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero he hf), by exact_mod_cast hN, fun x => ?_⟩
  have w815254 : (Ideal.absNorm w.asIdeal : NNReal) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    exact_mod_cast hN
  show (NumberField.HeightOneSpectrum.adicAbv F w (algebraMap E F x)) =
    (NumberField.HeightOneSpectrum.adicAbv E v x) ^ _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def,
    ← HeightOneSpectrum.valuation_liesOver F v w x, map_pow]
  have key : ∀ m : WithZero (Multiplicative ℤ), toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) m =
      toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) m ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    intro m
    have hbf : (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 :=
      w815254 ▸ NumberField.HeightOneSpectrum.absNorm_ne_zero w
    rw [w990767 w815254 _ hbf]
    exact w886583 (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hf hbf m
  rw [key]
  push_cast
  rw [← pow_mul, mul_comm]

end w779031


theorem w427771 {b : NNReal} (hb : b ≠ 0) {x : WithZero (Multiplicative ℤ)}
    (hx : x ≠ 0) : toNNReal hb x = b ^ WithZero.log x := by
  rw [toNNReal_neg_apply hb hx]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

open Classical in
def w140242 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    WithTop ℤ :=
  if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

theorem w192967 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x ≠ 0) : w140242 v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  simp [w140242, hx]

theorem w695253 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x = 0) : w140242 v x = ⊤ := by
  simp [w140242, hx]

def w252861 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (w140242 v) (w695253 v rfl) (by simp [w140242])
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [w695253]
      by_cases hy : y = 0
      · subst hy; simp [w695253]
      by_cases hxy : x + y = 0
      · rw [w695253 v hxy]; exact le_top
      have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
      have w309749 : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
      rw [w192967 v hx, w192967 v hy, w192967 v hxy]
      have hm := v.map_add x y
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v y) := (WithZero.log_le_log w309749 hvy).mpr hm
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg h1))
      · rw [max_eq_left h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v x) := (WithZero.log_le_log w309749 hvx).mpr hm
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg h1)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [w695253]
      by_cases hy : y = 0
      · subst hy; simp [w695253]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      rw [w192967 v hx, w192967 v hy, w192967 v hxy, v.map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy),
        neg_add, WithTop.coe_add])

theorem w705593 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    w252861 v x = w140242 v x := rfl

section w467117

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem w876474 (v : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Core.w034681 v (algebraMap (𝓞 E) E r) < 1 ↔ r ∈ v.asIdeal := by
  show (NumberField.HeightOneSpectrum.adicAbv E v) _ < 1 ↔ _
  unfold NumberField.HeightOneSpectrum.adicAbv
  exact HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) r

theorem w422272 (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ)
    (hc : 0 < c) (h : ∀ x : E, Core.w034681 w (algebraMap E F x) = Core.w034681 v x ^ c) :
    w.asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  show r ∈ v.asIdeal ↔ algebraMap (𝓞 E) (𝓞 F) r ∈ w.asIdeal
  rw [← w876474 v r, ← w876474 w, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E) E F, h]
  exact (pow_lt_one_iff_of_nonneg (by positivity) hc.ne').symm

theorem w160614 (v : HeightOneSpectrum (𝓞 E)) (x : E) (k : ℤ)
    (hk : w252861 (v.valuation E) x = (k : WithTop ℤ)) :
    Core.w034681 v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · rw [w705593, show w140242 (v.valuation E) x = ⊤ from if_pos hx] at hk
    exact absurd hk.symm WithTop.coe_ne_top
  rw [w705593, w192967 _ hx, WithTop.coe_inj] at hk
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv E v x) = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, w427771 _ hvx, ← hk, neg_neg,
    NNReal.coe_zpow]
  rfl

end w467117

end

end w733392.G.w561780

namespace w733392.G

open NumberField IsDedekindDomain

theorem w864986 : w022137 := by
  intro E F _ _ _ _ φ w
  letI : Algebra E F := φ.toAlgebra
  haveI := w.isPrime
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let w579066 : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := w.asIdeal.under (𝓞 E)
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  haveI : w.asIdeal.LiesOver w579066.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨hc, -, hx⟩ := w561780.w506747 w579066 w
  exact ⟨w579066, _, hc, hx⟩

theorem w322092 : w897831 := by
  intro E F _ _ _ _ φ v
  letI : Algebra E F := φ.toAlgebra
  haveI := v.isMaximal
  obtain ⟨Q, hQ, w953168⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := w953168
  obtain ⟨hc, -, hx⟩ := w561780.w506747 v w
  exact ⟨w, _, hc, hx⟩

theorem w550247 : w841307 := by
  intro E F _ _ _ _ φ v w c hc h
  letI : Algebra E F := φ.toAlgebra
  haveI : w.asIdeal.LiesOver v.asIdeal := w561780.w422272 v w c hc h
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨w561780.w252861 (v.valuation E), w561780.w252861 (w.valuation F),
    v.asIdeal.ramificationIdx' w.asIdeal, Nat.pos_of_ne_zero he, fun x => ?_,
    w561780.w160614 v, w561780.w160614 w⟩
  rw [w561780.w705593, w561780.w705593]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, w561780.w695253 _ rfl, w561780.w695253 _ rfl]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hn, succ_nsmul, WithTop.add_top]
  have w827762 : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  rw [w561780.w192967 _ hx, w561780.w192967 _ w827762]
  change _ = _ • (((-WithZero.log (v.valuation E x) : ℤ)) : WithTop ℤ)
  rw [show φ x = algebraMap E F x from rfl, ← HeightOneSpectrum.valuation_liesOver F v w x,
    WithZero.log_pow, ← WithTop.coe_nsmul, smul_neg]

end w733392.G

namespace w733392.G

open NumberField IsDedekindDomain

theorem w074708 : w577028 := by
  classical
  intro E F _ _ _ _ φ t w846707 w038255
  have w262397 : φ t ≠ 0 := (map_ne_zero φ).mpr w846707
  have w382869 : φ t ≠ 1 := fun h => w038255 (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨-, w056819, hSE, hE⟩ := w621521 E t w846707 w038255
  obtain ⟨-, w341306, w045178, hF⟩ := w621521 F (φ t) w262397 w382869
  have w177687 : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ E); positivity
  have w418463 : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ F); positivity
  rw [hE, hF, mul_div_cancel₀ _ w177687, mul_div_cancel₀ _ w418463]
  letI : Algebra E F := φ.toAlgebra
  have w974735 : ∀ v : HeightOneSpectrum (𝓞 E), ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, w953168⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, w953168⟩
  choose up w974735 using w974735
  have inj : Function.Injective up := by
    intro v v' w920957
    have h1 := (w974735 v).over
    have h2 := (w974735 v').over
    rw [w920957] at h1
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hN1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)),
      (1 : ℝ) ≤ (Ideal.absNorm u.asIdeal : ℝ) := fun u => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
  have w062291 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)) (x : K),
      u.valuation K x = 1 ↔ Core.w034681 u x = 1 := fun u x => ((w910201 _ u).1 x).symm
  calc ∑ v ∈ w056819, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ w056819, Real.log (Ideal.absNorm (up v).asIdeal : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        haveI := w974735 v
        obtain ⟨hc, hNN, -⟩ := w561780.w506747 v (up v)
        have hf : v.asIdeal.inertiaDeg' (up v).asIdeal ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl _ hc
        rw [hNN]
        exact Real.log_le_log (by linarith [hN1 v]) (le_self_pow₀ (hN1 v) hf)
    _ = ∑ w ∈ w056819.image up, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ ∑ w ∈ w341306, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨v, w573381, rfl⟩ := Finset.mem_image.mp hw
          haveI := w974735 v
          obtain ⟨hc, -, hx⟩ := w561780.w506747 v (up v)
          have w373821 := (hSE v).mp w573381
          refine (w045178 (up v)).mpr ?_
          have key : ∀ x : E, (up v).valuation F (φ x) ≠ 1 ↔ v.valuation E x ≠ 1 := by
            intro x
            rw [Ne, Ne, w062291, w062291, show φ x = algebraMap E F x from rfl, hx,
              pow_eq_one_iff_of_nonneg (by positivity) hc.ne']
          rw [show (1 : F) - φ t = φ (1 - t) by rw [map_sub, map_one], key, key]
          exact w373821
        · intro w _ _
          exact Real.log_nonneg (hN1 w)

end w733392.G
