import P.M62636
import P.M32929

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.E.w590302
open Filter Topology IsUltrametricDist NormedSpace
open scoped Nat

variable {l : ℕ} [Fact l.Prime]
theorem w269440 {z : ℤ} {j : ℕ} (h : ‖(z : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j) : (l : ℤ) ^ j ∣ z := by
  rw [Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg] at h
  exact (Padic.norm_int_le_pow_iff_dvd z j).1 h

theorem v236714 (m : ℕ) : ‖((m ! : ℚ_[l]))⁻¹‖ * ‖(l : ℚ_[l])‖ ^ m ≤ ‖(l : ℚ_[l])‖⁻¹ := by
  have p0 := w575353 (l := l)
  have h1 : ¬ l ^ (m + 1) ∣ m ! := fun h => by
    have h2 := (padicValNat_dvd_iff_le m.factorial_ne_zero).1 h
    have h3 := sub_one_mul_padicValNat_factorial (p := l) m
    have h4 : 1 ≤ l - 1 := by have := (Fact.out : l.Prime).two_le; omega
    have h5 := Nat.mul_le_mul_right (padicValNat l m !) h4
    omega
  have h2 : ‖(l : ℚ_[l])‖ ^ (m + 1) < ‖(m ! : ℚ_[l])‖ := lt_of_not_ge fun h =>
    h1 (by exact_mod_cast w269440 (l := l) (z := (m ! : ℕ)) (j := m + 1) (by rwa [Int.cast_natCast]))
  rw [norm_inv, inv_mul_le_iff₀ (lt_trans (by positivity) h2), le_mul_inv_iff₀ p0, ← pow_succ]
  exact h2.le

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸]

theorem w570589 : 0 < (expSeries ℚ_[l] 𝔸).radius := by
  refine lt_of_lt_of_le ?_ ((expSeries ℚ_[l] 𝔸).le_radius_of_bound (‖(l : ℚ_[l])‖⁻¹ * max 1 ‖(1 : 𝔸)‖)
    (r := ‖(l : ℚ_[l])‖₊) fun m => ?_)
  · exact ENNReal.coe_pos.2 (nnnorm_pos.2 w702372)
  · have h : ‖expSeries ℚ_[l] 𝔸 m‖ ≤ ‖((m ! : ℚ_[l]))⁻¹‖ * max 1 ‖(1 : 𝔸)‖ :=
      (norm_smul_le _ (ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[l] m 𝔸)).trans
        (mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (v236714 m) (by positivity)

theorem w479130 {x : 𝔸} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : Summable fun m : ℕ => ‖((m ! : ℚ_[l]))⁻¹ • x ^ m‖ := by
  have p0 := w575353 (l := l)
  have k : ∀ m : ℕ, ‖x ^ m‖ ≤ ‖(1 : 𝔸)‖ * (‖(l : ℚ_[l])‖ ^ 2) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ x, pow_succ (‖(l : ℚ_[l])‖ ^ 2), ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) (by positivity))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_of_lt_one p0.le v385814).mul_left (‖(l : ℚ_[l])‖⁻¹ * ‖(1 : 𝔸)‖))
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (k m) (norm_nonneg _)).trans ?_
  have := mul_le_mul_of_nonneg_right (v236714 (l := l) m) (show 0 ≤ ‖(1 : 𝔸)‖ * ‖(l : ℚ_[l])‖ ^ m by positivity)
  refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring

theorem w721243 (δ : 𝔸) (Φ : 𝔸 →ₗ[ℚ_[l]] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) (m : ℕ) :
    δ ^ m * Φ 1 = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, m.choose p.1 • (Φ (δ ^ p.1) * δ ^ p.2) := by
  have c : Commute (LinearMap.mulLeft ℚ_[l] δ - LinearMap.mulRight ℚ_[l] δ) (LinearMap.mulRight ℚ_[l] δ) :=
    (LinearMap.commute_mulLeft_right δ δ).sub_left (Commute.refl _)
  have k : ∀ i : ℕ, ((LinearMap.mulLeft ℚ_[l] δ - LinearMap.mulRight ℚ_[l] δ) ^ i) (Φ 1) = Φ (δ ^ i) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', h]; rfl
  have e := LinearMap.congr_fun (c.add_pow' m) (Φ 1)
  rw [sub_add_cancel, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, LinearMap.sum_apply] at e
  rw [e]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, (c.pow_pow _ _).eq, Module.End.mul_apply, k, LinearMap.pow_mulRight, LinearMap.mulRight_apply]

theorem w548247 [CompleteSpace 𝔸] {δ : 𝔸} (hδ : ‖δ‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (Φ : 𝔸 →L[ℚ_[l]] 𝔸)
    (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) : exp δ * Φ 1 = Φ (exp δ) * exp δ := by
  have s := w479130 hδ
  have s' : Summable fun m : ℕ => ‖Φ (((m ! : ℚ_[l]))⁻¹ • δ ^ m)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => Φ.le_opNorm _) (s.mul_left _)
  have e : exp δ = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • δ ^ m := congrFun (exp_eq_tsum (𝕂 := ℚ_[l])) δ
  rw [e, Φ.map_tsum s.of_norm, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s' s, ← s.of_norm.tsum_mul_right]
  refine tsum_congr fun m => ?_
  have b := w721243 δ Φ.toLinearMap h m
  simp only [ContinuousLinearMap.coe_coe] at b
  rw [smul_mul_assoc, b, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have f : ∀ k : ℕ, (k ! : ℚ_[l]) ≠ 0 := fun k => Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [map_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, Nat.cast_add_choose, div_eq_mul_inv,
    inv_mul_cancel_left₀ (f _), mul_inv]

variable [IsUltrametricDist 𝔸]

theorem w953290 {δ : 𝔸} (h : ‖δ - 1‖ ≤ 1) (m : ℕ) : ‖δ ^ m - 1‖ ≤ ‖δ - 1‖ := by
  obtain ⟨c, d, e⟩ := w919658 h m
  rw [add_sub_cancel] at e
  rw [e, add_assoc, add_sub_cancel_left]
  exact (norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_nsmul_le _ m) ((w962180 h c).trans d))

theorem w464404 {x : 𝔸} (h : ‖x‖ ≤ 1) (b : 𝔸) (m : ℕ) :
    ∃ r, ‖r‖ ≤ ‖x‖ * ‖x * b - b * x‖ ∧ (1 + x) ^ m * b - b * (1 + x) ^ m = m • (x * b - b * x) + r := by
  induction m with
  | zero => exact ⟨0, by rw [norm_zero]; positivity, by simp⟩
  | succ m ih =>
    obtain ⟨r, d, e⟩ := ih
    have y := w953290 (δ := 1 + x) (by rwa [add_sub_cancel_left]) m
    rw [add_sub_cancel_left] at y
    refine ⟨((1 + x) ^ m - 1) * (x * b - b * x) + r + (m • (x * b - b * x) * x + r * x), ?_, ?_⟩
    · refine (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le ?_ d))
        ((norm_add_le_max _ _).trans (max_le ?_ ((w962180 h r).trans d))))
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right y (norm_nonneg _))
      · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_nsmul_le _ m) (norm_nonneg _)).trans_eq
          (mul_comm _ _))
    · rw [pow_succ, succ_nsmul]
      generalize (1 + x) ^ m = P at e
      generalize hc : m • (x * b - b * x) = c at e
      linear_combination (norm := noncomm_ring) e * (1 + x)

theorem w070838 {δ X : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) {a : ℕ → 𝔸} (ha : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k)
    (hX : Tendsto a atTop (𝓝 X)) {b : 𝔸} (hb : X * b = b * X) : δ * b = b * δ := by
  have p0 := w575353 (l := l)
  have p1 := v385814 (l := l)
  have p2 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ p0.le p1.le
  have st : ∀ k, ‖a k * b - b * a k‖ ≤ ‖a (k + 1) * b - b * a (k + 1)‖ := fun k => by
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
      have := (w953290 (h.trans p2) (l ^ k)).trans h
      rwa [← ha, add_sub_cancel_left] at this
    obtain ⟨r, d, e⟩ := w464404 (n1.trans p2) b l
    rw [ha, ← pow_mul, ← pow_succ, ← ha, ← Nat.cast_smul_eq_nsmul ℚ_[l]] at e
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul _ (_ - _), norm_pow] at d
    have e' : (l : ℚ_[l]) ^ (k + 1) • (a k * b - b * a k) = (l : ℚ_[l]) ^ (k + 1) • (a (k + 1) * b - b * a (k + 1)) + -r := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at e
      linear_combination (norm := module) -e
    have w570428 := norm_add_le_max ((l : ℚ_[l]) ^ (k + 1) • (a (k + 1) * b - b * a (k + 1))) (-r)
    rw [← e', norm_smul, norm_smul, norm_neg, norm_pow] at w570428
    have w794211 : 0 < ‖(l : ℚ_[l])‖ ^ (k + 1) := by positivity
    rcases le_max_iff.1 w570428 with w074350 | w074350
    · exact le_of_mul_le_mul_left w074350 w794211
    · have w809400 := w074350.trans (d.trans (mul_le_mul_of_nonneg_right n1 (by positivity)))
      have w888237 : ‖a k * b - b * a k‖ ≤ ‖(l : ℚ_[l])‖ * ‖a k * b - b * a k‖ := le_of_mul_le_mul_left (w809400.trans_eq (by ring)) w794211
      have w539055 : ‖a k * b - b * a k‖ ≤ 0 := by nlinarith [norm_nonneg (a k * b - b * a k)]
      exact w539055.trans (norm_nonneg _)
  have := ge_of_tendsto' ((hX.mul_const b).sub (hX.const_mul b)).norm fun k => monotone_nat_of_le_succ st k.zero_le
  rw [hb, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at this
  have a0 := ha 0
  rw [pow_zero, pow_zero, pow_one, one_smul] at a0
  rw [← a0, add_mul, mul_add, this, one_mul, mul_one]
end

open Matrix w581521.L
variable {n : ℕ} {L : w148367 n}

theorem v551004 : ‖(1 : w427199 n ℚ_[l])‖ ≤ 1 := (w968726 zero_le_one).2 fun i j => by
  rw [one_apply]; split_ifs <;> simp

theorem w244725 {v : w427199 n ℚ_[l]} (h : ‖v - 1‖ < 1) : ∃ v', v * v' = 1 ∧ ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 := by
  have u := isUnit_one_sub_of_norm_lt_one (x := 1 - v) (by rwa [norm_sub_rev])
  rw [sub_sub_cancel] at u
  obtain ⟨v', e⟩ := u.exists_right_inv
  refine ⟨v', e, ?_, (w338351 h v').trans ?_⟩
  · have := norm_add_le_max (v - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le v551004)
  · rw [sub_mul, e, one_mul, add_sub_cancel]
    exact v551004

theorem w232733 {y : w295602 n ℚ_[l]} (h : ‖ad L ℚ_[l] y‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : w954675 L (exp (ad L ℚ_[l] y)) := fun x => by
  have := w548247 h (w447472 L ℚ_[l] ∘ₗ LinearMap.applyₗ x ∘ₗ (toLin' (R := ℚ_[l]) (m := Fin n) (n := Fin n)).toLinearMap).toContinuousLinearMap
    fun b => (congrArg (ad L ℚ_[l]) (mulVec_mulVec x _ b).symm).trans (w343292 y (b *ᵥ x))
  exact (congrArg (fun z => exp (ad L ℚ_[l] y) * ad L ℚ_[l] z) (one_mulVec x).symm).trans this

theorem w071757 (a : w295602 n ℚ_[l] →ₗ[ℚ_[l]] w427199 n ℚ_[l]) (P : w427199 n ℚ_[l]) (y : w295602 n ℚ_[l]) : ContinuousAt (fun v => exp (a v)) 0 ∧
    ∃ f : w295602 n ℚ_[l] →L[ℚ_[l]] w295602 n ℚ_[l], (∀ v, f v = P *ᵥ v + a v *ᵥ y) ∧
      HasStrictFDerivAt (fun v => exp (a v) *ᵥ (y + P *ᵥ v)) f 0 := by
  let B : w427199 n ℚ_[l] →L[ℚ_[l]] w295602 n ℚ_[l] →L[ℚ_[l]] w295602 n ℚ_[l] :=
    (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt exp (1 : w427199 n ℚ_[l] →L[ℚ_[l]] w427199 n ℚ_[l]) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero_of_radius_pos w570589
  have h2 := h1.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt
  exact ⟨h2.continuousAt, _, fun v => by simp [B, add_comm]; rfl,
    ((B.hasStrictFDerivAt.comp 0 h2).clm_apply ((B P).hasStrictFDerivAt.const_add y) :)⟩

theorem w145443 {K : Type} [Field K] {A : w427199 n K} (h : (minpoly K A).Separable) {x : w295602 n K} (e : A *ᵥ A *ᵥ x = 0) : A *ᵥ x = 0 := by
  have k := minpoly.aeval K A
  generalize minpoly K A = μ at h k
  have e1 := μ.divX_mul_X_add
  have e2 := μ.divX.divX_mul_X_add
  have w475049 := congrArg (· *ᵥ x) k
  rw [← e1, ← e2] at w475049
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_mulVec,
    ← mulVec_mulVec, e, mulVec_zero, zero_add, smul_mulVec, one_mulVec, zero_mulVec] at w475049
  by_cases c0 : μ.coeff 0 = 0
  · rw [c0, zero_smul, add_zero] at w475049
    refine (smul_eq_zero.1 w475049).resolve_left fun c1 => Polynomial.not_isUnit_X (h.squarefree Polynomial.X ⟨μ.divX.divX, ?_⟩)
    rw [c0, map_zero, add_zero] at e1
    rw [c1, map_zero, add_zero] at e2
    linear_combination -e1 - Polynomial.X * e2
  · have w303567 := congrArg (A *ᵥ ·) w475049
    simp only [mulVec_add, mulVec_smul, e, smul_zero, zero_add, mulVec_zero] at w303567
    exact (smul_eq_zero.1 w303567).resolve_left c0

theorem w358394 {a : w295602 n ℚ_[l]} (h : ∀ x, ad L ℚ_[l] a *ᵥ ad L ℚ_[l] a *ᵥ x = 0 → ad L ℚ_[l] a *ᵥ x = 0)
    (w085426 : ∀ b b', ad L ℚ_[l] a *ᵥ b = 0 → ad L ℚ_[l] a *ᵥ b' = 0 → ad L ℚ_[l] b *ᵥ b' = 0) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ t in 𝓝 a, ∃ (v : w427199 n ℚ_[l]) (a' : w295602 n ℚ_[l]), w954675 L v ∧ ‖v - 1‖ < ε ∧ t = v *ᵥ a' ∧
      ∀ z, ad L ℚ_[l] a' *ᵥ z = 0 → ad L ℚ_[l] a *ᵥ z = 0 := by
  obtain ⟨π, hπ⟩ := (LinearMap.ker (ad L ℚ_[l] a).mulVecLin).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨P, w047994, w260135⟩ : ∃ P : w427199 n ℚ_[l], (∀ z, ad L ℚ_[l] a *ᵥ P *ᵥ z = 0) ∧ ∀ z, ad L ℚ_[l] a *ᵥ z = 0 → P *ᵥ z = z :=
    ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ π), fun z => by rw [LinearMap.toMatrix'_mulVec]; exact (π z).2, fun z hz => by
      rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨z, hz⟩)⟩
  have inj : ∀ z, (P - ad L ℚ_[l] a) *ᵥ z = 0 → z = 0 := fun z hz => by
    rw [sub_mulVec, sub_eq_zero] at hz
    have k := h z (hz ▸ w047994 z)
    rw [← w260135 z k, hz, k]
  have dt : (P - ad L ℚ_[l] a).det ≠ 0 := fun d => by
    obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.2 d
    exact z0 (inj z hz)
  obtain ⟨c1, f, f1, f2⟩ := w071757 (w447472 L ℚ_[l]) P a
  have sj : f.toLinearMap.range = ⊤ := LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun z hz => inj z (by
      rw [sub_mulVec, sub_eq_add_neg, ← w605519]; exact (f1 z).symm.trans hz)))
  have m := f2.map_nhds_eq_of_surj sj
  simp only [map_zero, exp_zero, mulVec_zero, add_zero, one_mulVec] at m
  rw [← m, eventually_map]
  have c0 : Continuous (ad L ℚ_[l]) := (w447472 L ℚ_[l]).continuous_on_pi
  have c2 : Continuous fun v : w295602 n ℚ_[l] => (P - ad L ℚ_[l] (a + P *ᵥ v)).det :=
    (continuous_const.sub (c0.comp (continuous_const.add (continuous_const.matrix_mulVec continuous_id)))).matrix_det
  have w456038 := Metric.tendsto_nhds.1 c1 ε e
  have w475049 := Metric.tendsto_nhds.1 ((w447472 L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (w575353 (l := l)) 2)
  have w303567 := (c2.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using dt)
  filter_upwards [w456038, w475049, w303567] with v d1 d2 d3
  simp only [map_zero, exp_zero, dist_eq_norm, sub_zero] at d1 d2
  refine ⟨_, _, w232733 (y := v) d2.le, d1, rfl, fun z hz => ?_⟩
  have w617143 : z - P *ᵥ z = 0 := eq_zero_of_mulVec_eq_zero d3 (by
    rw [sub_mulVec, mulVec_sub, mulVec_sub, w260135 _ (w047994 z), hz, w085426 _ _ (by rw [mulVec_add, w567354, w047994, add_zero]) (w047994 z)]
    simp)
  rw [sub_eq_zero.1 w617143]
  exact w047994 z

end w581521.E.w590302
