module
public import P.M49703

@[expose] public section

namespace w387988.w688967

open w351061 IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

theorem w435678 (p : ℕ) (hp : (2 : ℝ) ^ 200 ≤ p) : 138 ≤ log p := by
  have h2 : (0 : ℝ) < 2 ^ 200 := by positivity
  have h := Real.log_le_log h2 hp
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem w613216 : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs : (1728 : F) = ∑ _i ∈ Finset.range 1728, (1 : F) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    norm_num
  have h := Height.logHeight₁_sum_le (Finset.range 1728) (fun _ => (1 : F))
  simp only [Height.logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range,
    NumberField.totalWeight_eq_finrank] at h
  rw [← hs] at h
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at h
  linarith

theorem w914616 (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : (2 : ℝ) ^ 200 ≤ p) (hc : W.c₄ = 0 ∨ W.c₆ = 0) : ht (w420111 W) ≤ log p ^ 21 := by
  have hL := w435678 p hp
  have w831488 : log p ≤ log p ^ 21 := by
    calc log p = log p ^ 1 := (pow_one _).symm
      _ ≤ log p ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rcases hc with hc | hc
  · have : w420111 W = 0 := by simp [w420111, hc]
    rw [this]
    unfold ht
    rw [Height.logHeight₁_zero, zero_div]
    linarith
  · have hj : w420111 W = 1728 := by
      have hr := W.c_relation
      rw [hc] at hr
      unfold w420111
      rw [div_eq_iff hΔ]
      linear_combination -hr
    rw [hj]
    have h1 := w613216 (F := F)
    have h2 : log (1728 : ℝ) ≤ log p := by
      apply Real.log_le_log (by norm_num)
      calc (1728 : ℝ) ≤ 2 ^ 200 := by norm_num
        _ ≤ p := hp
    linarith

def w159316 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem w588622 : w854032 = w159316 2170 := rfl

theorem w099248 (k : ℕ) (hk : 11 ≤ k) : 2 ^ 2000 ≤ w159316 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

theorem w672791 : w336002 = w159316 160 := rfl

theorem w658298 {a b : ℕ} (h : a ≤ b) : w159316 a ≤ w159316 b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem w191904 : w336002 ≤ w854032 := by
  rw [w672791, w588622]
  exact w658298 (by norm_num)

theorem w852859 (p : ℕ) (hp : w854032 ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ w854032 :=
    w588622 ▸ w099248 2170 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

omit [NumberField F] in
theorem w659062 (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    w465311 W (σ * τ) P = w465311 W σ (w465311 W τ P) := by
  cases P <;> rfl

omit [NumberField F] in
theorem w150913 (W : WeierstrassCurve F) (P : w316265 W) :
    w465311 W 1 P = P := by
  cases P <;> rfl

omit [NumberField F] in
theorem w527423 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    w465311 W σ⁻¹ (w465311 W σ P) = P := by
  rw [← w659062, inv_mul_cancel, w150913]

theorem w771494 (p : ℕ) (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp

omit [NumberField F] in
theorem w227578 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ v, w465311 W σ (e v) = e (M *ᵥ v) := by
  have hex : ∀ v, ∃ w, e w = w465311 W σ (e v) := by
    intro v
    obtain ⟨w, hw⟩ := he.2 (w465311 W σ (e v)) (by
      rw [← map_nsmul, ← map_nsmul, w771494, map_zero, map_zero])
    exact ⟨w, hw⟩
  choose f hf using hex
  let fa : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := he.1 (by rw [hf, map_zero, map_zero])
      map_add' := fun v w => he.1 (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  refine ⟨LinearMap.toMatrix' (fa.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf v).symm

omit [NumberField F] in
theorem w475706 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e) :
    ∃ G : Subgroup (GL (Fin 2) (ZMod p)),
      (∀ σ, ∃ g ∈ G, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v)) ∧
      ∀ g ∈ G, ∃ σ, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v) := by
  let S : Set (GL (Fin 2) (ZMod p)) :=
    {g | ∃ σ, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v)}
  have hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro a b ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, fun v => ?_⟩
    rw [w659062, hτ, hσ, Units.val_mul, Matrix.mulVec_mulVec]
  have w313712 : (1 : GL (Fin 2) (ZMod p)) ∈ S := ⟨1, fun v => by rw [w150913, Units.val_one,
    Matrix.one_mulVec]⟩
  have hinv : ∀ a, a ∈ S → a⁻¹ ∈ S := by
    rintro a ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun v => ?_⟩
    have h := hσ ((a⁻¹ : GL (Fin 2) (ZMod p)) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    rw [← h, w527423]
  refine ⟨{ carrier := S, mul_mem' := hmul _ _, one_mem' := w313712, inv_mem' := hinv _ },
    fun σ => ?_, fun g hg => hg⟩
  obtain ⟨M, hM⟩ := w227578 W p e he σ
  obtain ⟨N, hN⟩ := w227578 W p e he σ⁻¹
  have hMN : M * N = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    apply he.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hM, ← hN,
      Matrix.one_mulVec, ← w659062, mul_inv_cancel, w150913]
  have hNM : N * M = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    apply he.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hN, ← hM,
      Matrix.one_mulVec, w527423]
  exact ⟨⟨M, N, hMN, hNM⟩, ⟨σ, hM⟩, hM⟩

omit [NumberField F] in
theorem w638073 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hJt : J.trace = 0)
    (w513829 : ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1))
    (hns : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0) : w158996 W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [Matrix.trace_transpose, hJt], fun a => by
    rw [Matrix.det_transpose]; exact hns a⟩, fun σ => ?_⟩
  obtain ⟨g, hg, hσ⟩ := hG σ
  rcases w513829 g hg with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    have hb : b = g.1 *ᵥ a := he.1 (by rw [← hab, hσ])
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose, hσ, Matrix.mulVec_mulVec, hb,
      Matrix.mulVec_mulVec, Units.val_one, one_smul]
    exact congrArg (fun M => e (M *ᵥ a)) hc
  · refine ⟨-1, fun a b hab => ?_⟩
    have hb : b = g.1 *ᵥ a := he.1 (by rw [← hab, hσ])
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose, hσ, Matrix.mulVec_mulVec, hb,
      Matrix.mulVec_mulVec, Units.val_neg, Units.val_one, neg_smul, one_smul, ← map_neg,
      ← Matrix.neg_mulVec]
    exact congrArg (fun M => e (M *ᵥ a)) hc

omit [NumberField F] in
theorem w348542 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v))
    (v : Fin 2 → ZMod p) (w961853 : v ≠ 0)
    (w573381 : ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) :
    addOrderOf (e v) = p ∧ ∀ σ, w465311 W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
  have hv1 : p • v = 0 := w771494 p v
  refine ⟨?_, fun σ => ?_⟩
  · rw [addOrderOf_injective e he.1]
    exact addOrderOf_eq_prime hv1 w961853
  · obtain ⟨g, hg, hσ⟩ := hG σ
    obtain ⟨c, hc⟩ := w573381 g hg
    rw [hσ, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

theorem w034790 {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hM : M ≠ 0) (v w : Fin 2 → K) (w573381 : M *ᵥ v = 0) (hw : M *ᵥ w = 0) :
    v 0 * w 1 - v 1 * w 0 = 0 := by
  have w961853 := congrFun w573381 0
  have hv1 := congrFun w573381 1
  have hw0 := congrFun hw 0
  have hw1 := congrFun hw 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at w961853 hv1 hw0 hw1
  by_contra hD
  have w614099 : M 0 0 = 0 := (mul_eq_zero.mp (by linear_combination w 1 * w961853 - v 1 * hw0 :
    M 0 0 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have w704676 : M 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * hw0 - w 0 * w961853 :
    M 0 1 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have w931234 : M 1 0 = 0 := (mul_eq_zero.mp (by linear_combination w 1 * hv1 - v 1 * hw1 :
    M 1 0 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have w341140 : M 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * hw1 - w 0 * hv1 :
    M 1 1 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  apply hM
  ext i j
  fin_cases i <;> fin_cases j
  exacts [w614099, w704676, w931234, w341140]

theorem w501205 {K : Type} [Field K] (v w : Fin 2 → K) (w573381 : v ≠ 0)
    (hD : v 0 * w 1 - v 1 * w 0 = 0) : ∃ c : K, w = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => w573381 (by ext i; fin_cases i <;> simp [h0, h1])
    have hw0 : w 0 = 0 := by
      have : v 1 * w 0 = 0 := by rw [h0] at hD; linear_combination -hD
      exact (mul_eq_zero.mp this).resolve_left h1
    refine ⟨w 1 / v 1, ?_⟩
    ext i; fin_cases i <;> simp [h0, hw0, h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hD

omit [NumberField F] in
theorem w445471 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (w729210 : 5 ≤ p)
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hJt : J.trace = 0) (w485398 : J.det ≠ 0)
    (w513829 : ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) (a : ZMod p)
    (ha : a ^ 2 + J.det = 0) :
    ∃ T : Fin 2 → w316265 W, (∀ i, addOrderOf (T i) = p) ∧
      T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
      (∀ σ i, ∃ j, w465311 W σ (T i) ∈ AddSubgroup.zmultiples (T j)) ∧
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ R : w316265 W, p • R = 0 → (w465311 W (τ ^ 3) R).xRep = R.xRep) →
          w465311 W τ (T 0) ∈ AddSubgroup.zmultiples (T 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply w485398
    simpa using ha
  rw [Matrix.trace_fin_two] at hJt
  have w213934 : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have key : ∀ (b : ZMod p) (w : Fin 2 → ZMod p),
      (J - b • 1) *ᵥ w = J *ᵥ w - b • w := by
    intro b w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have w557112 : ∀ b : ZMod p, b ^ 2 = a ^ 2 → (J - b • 1).det = 0 := by
    intro b hb
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      smul_eq_mul, mul_one, mul_zero, sub_zero]
    linear_combination ha + hb - b * hJt - w213934
  have w531709 : ∀ b : ZMod p, b ≠ 0 → J - b • 1 ≠ 0 := by
    intro b hb h
    have w783849 := congrFun (congrFun h 0) 0
    have w206190 := congrFun (congrFun h 1) 1
    simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, Matrix.zero_apply, sub_eq_zero] at w783849 w206190
    rw [w783849, w206190] at hJt
    exact mul_ne_zero h2 hb (by linear_combination hJt)
  have w648953 : ∀ b : ZMod p, b ≠ 0 → ∀ v w : Fin 2 → ZMod p, v ≠ 0 →
      J *ᵥ v = b • v → J *ᵥ w = b • w → ∃ c : ZMod p, w = c • v := by
    intro b hb v w w573381 w353089 w607588
    exact w501205 v w w573381 (w034790 _ (w531709 b hb) v w
      (by rw [key, w353089, sub_self]) (by rw [key, w607588, sub_self]))
  have hcontra : ∀ b : ZMod p, b ≠ 0 → ∀ w : Fin 2 → ZMod p, w ≠ 0 →
      b • w ≠ -(b • w) := by
    intro b hb w hw h
    have h3 : (2 * b) • w = 0 := by
      rw [two_mul, add_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    rcases smul_eq_zero.mp h3 with h' | h'
    · exact mul_ne_zero h2 hb h'
    · exact hw h'
  obtain ⟨v1, hv1, w462942⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (w557112 a rfl)
  rw [key, sub_eq_zero] at w462942
  obtain ⟨v2, w291978, w005861⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (w557112 (-a) (by ring))
  rw [key, sub_eq_zero] at w005861
  have w608212 : -a ≠ 0 := neg_ne_zero.mpr ha0
  have w472461 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → addOrderOf (e v) = p := by
    intro v w573381
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime (by ext i; simp) w573381
  have hmem : ∀ (c : ZMod p) (v : Fin 2 → ZMod p),
      e (c • v) ∈ AddSubgroup.zmultiples (e v) := by
    intro c v
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have hcomm : ∀ g : GL (Fin 2) (ZMod p), g.1 * J = J * g.1 → ∀ w : Fin 2 → ZMod p,
      J *ᵥ (g.1 *ᵥ w) = g.1 *ᵥ (J *ᵥ w) := by
    intro g hg w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hg]
  have hanti : ∀ g : GL (Fin 2) (ZMod p), g.1 * J = -(J * g.1) → ∀ w : Fin 2 → ZMod p,
      J *ᵥ (g.1 *ᵥ w) =
        -(g.1 *ᵥ (J *ᵥ w)) := by
    intro g hg w
    have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← hg']
  have w102701 : ∀ g ∈ G, ∀ (b : ZMod p) (v w : Fin 2 → ZMod p), b ≠ 0 → v ≠ 0 →
      w ≠ 0 → J *ᵥ v = b • v → J *ᵥ w = (-b) • w →
        (∃ c : ZMod p, g.1 *ᵥ v = c • v) ∨
          ∃ c : ZMod p, g.1 *ᵥ v = c • w := by
    intro g hg b v w hb w573381 hw w353089 w607588
    rcases w513829 g hg with hc | hc
    · left
      exact w648953 b hb v _ w573381 w353089 (by rw [hcomm g hc, w353089, Matrix.mulVec_smul])
    · right
      exact w648953 (-b) (neg_ne_zero.mpr hb) w _ hw w607588
        (by rw [hanti g hc, w353089, Matrix.mulVec_smul, neg_smul])
  refine ⟨![e v1, e v2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact w472461 v1 hv1
    · exact w472461 v2 w291978
  · rintro ⟨n, hn⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hn
    rw [← map_zsmul] at hn
    have w573381 : v2 = (n : ZMod p) • v1 := by rw [Int.cast_smul_eq_zsmul]; exact (he.1 hn).symm
    apply hcontra a ha0 v2 w291978
    rw [← neg_smul, ← w005861, w573381, Matrix.mulVec_smul, w462942, smul_comm]
  · intro σ i
    obtain ⟨g, hg, hσ⟩ := hG σ
    have h0 : ∃ j, w465311 W σ (e v1) ∈ AddSubgroup.zmultiples (![e v1, e v2] j) := by
      rcases w102701 g hg a v1 v2 ha0 hv1 w291978 w462942 w005861 with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨0, ?_⟩
        rw [hσ, hc]
        exact hmem c v1
      · refine ⟨1, ?_⟩
        rw [hσ, hc]
        exact hmem c v2
    have h1 : ∃ j, w465311 W σ (e v2) ∈ AddSubgroup.zmultiples (![e v1, e v2] j) := by
      rcases w102701 g hg (-a) v2 v1 w608212 w291978 hv1 w005861 (by rw [neg_neg]; exact w462942) with
        ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨1, ?_⟩
        rw [hσ, hc]
        exact hmem c v2
      · refine ⟨0, ?_⟩
        rw [hσ, hc]
        exact hmem c v1
    fin_cases i
    exacts [h0, h1]
  · intro τ hx
    obtain ⟨g, hg, hσ⟩ := hG τ
    change w465311 W τ (e v1) ∈ AddSubgroup.zmultiples (e v1)
    rcases w513829 g hg with hc | hc
    · obtain ⟨c, hc'⟩ := w648953 a ha0 v1 _ hv1 w462942 (by rw [hcomm g hc, w462942, Matrix.mulVec_smul])
      rw [hσ, hc']
      exact hmem c v1
    · exfalso
      obtain ⟨u, hu⟩ : ∃ u, u = g.1 *ᵥ
          (g.1 *ᵥ (g.1 *ᵥ v1)) :=
        ⟨_, rfl⟩
      have w570746 : w465311 W (τ ^ 3) (e v1) = e u := by
        rw [pow_three, w659062, w659062, hσ, hσ, hσ, hu]
      have hp1 : p • e v1 = 0 := by
        rw [← map_nsmul, show p • v1 = 0 by ext i; simp, map_zero]
      have hx1 := hx (e v1) hp1
      rw [w570746, Affine.Point.xRep_eq_xRep_iff, ← map_neg] at hx1
      have w149917 : J *ᵥ u = -(a • u) := by
        rw [hu]
        simp only [hanti g hc, Matrix.mulVec_neg, neg_neg, w462942, Matrix.mulVec_smul]
      rcases hx1 with h | h
      · rw [he.1 h] at w149917
        exact hcontra a ha0 v1 hv1 (w462942 ▸ w149917)
      · rw [he.1 h, Matrix.mulVec_neg, w462942, smul_neg, neg_neg] at w149917
        exact hcontra a ha0 v1 hv1 w149917.symm

end w387988.w688967
