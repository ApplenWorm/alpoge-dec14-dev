import P.M83859
import P.M62028
import P.M67993
import P.M31669

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex Filter Topology
open NormedSpace (exp)
variable {n r : ℕ} {L : w148367 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

open scoped Matrix.Norms.Operator in
theorem w790402 {M : w427199 n ℝ} {v : w295602 n ℝ} {a : ℝ} (h : M *ᵥ v = a • v) : exp M *ᵥ v = Real.exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Real.exp_eq_exp_ℝ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

theorem w938564 {y u k w : w295602 n ℝ} {c μ : ℝ} (h : y ∈ w715738 L) (a1 : ad L ℝ y *ᵥ k = 0) (a2 : ad L ℝ u *ᵥ k = w)
    (a3 : ad L ℝ u *ᵥ w = (4 * c) • k) (w560602 : ad L ℝ u *ᵥ y = μ • w) (w531508 : ad L ℝ y *ᵥ ad L ℝ y *ᵥ w = -w) (w450000 : k ≠ 0)
    (c0 : c ≠ 0) : 0 < c ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * c * q ^ 2 = 1 → y + μ • ((p - 1) • k + q • w) ∈ v202846 L y := by
  have c1 : 0 < c := by
    have w747348 := (w396750 h).dotProduct_mulVec_pos w450000
    have w583709 := (w396750 h).posSemidef.dotProduct_mulVec_nonneg w
    have w462446 := w519622 (L := L) u k w
    rw [star_trivial, w581521.L.w814766, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at w747348 w583709
    rw [show w178655 L y *ᵥ w = -w from w936305.2 w531508, mulVec_neg, dotProduct_neg, neg_neg] at w583709
    rw [w178655, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, one_mulVec] at w747348
    rw [a2, a3, mulVec_smul, dotProduct_smul, smul_eq_mul] at w462446
    exact c0.symm.lt_of_le (by_contra fun z => by nlinarith [not_le.1 z])
  refine ⟨c1, fun p q p0 e => ?_⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, a ≠ 0 ∧ 4 * c = a * a :=
    ⟨_, (Real.sqrt_pos.2 (by positivity)).ne', (Real.mul_self_sqrt (by positivity)).symm⟩
  rw [ha] at a3 e
  have ρ : 0 < p + a * q := by_contra fun z => by nlinarith [not_lt.1 z]
  have d := w421469 ((Real.log (p + a * q) / a) • u) (mem_connectedComponentIn h : y ∈ v202846 L y)
  have f : ∀ (b : ℝ) v, ad L ℝ u *ᵥ v = (b * a) • v →
      exp (ad L ℝ ((Real.log (p + a * q) / a) • u)) *ᵥ v = Real.exp (b * Real.log (p + a * q)) • v := fun b v s =>
    w790402 (by rw [w758509, smul_mulVec, s, smul_smul]; congr 1; field_simp)
  have w085608 := f 0 (y - μ • k) (by rw [mulVec_sub, mulVec_smul, a2, w560602]; simp)
  have f1 := f 1 (a • k + w) (by rw [mulVec_add, mulVec_smul, a2, a3]; module)
  have f2 := f (-1) (a • k - w) (by rw [mulVec_sub, mulVec_smul, a2, a3]; module)
  rw [zero_mul, Real.exp_zero, mulVec_sub, mulVec_smul] at w085608
  rw [one_mul, Real.exp_log ρ, mulVec_add, mulVec_smul] at f1
  rw [neg_one_mul, Real.exp_neg, Real.exp_log ρ, mulVec_sub, mulVec_smul,
    inv_eq_of_mul_eq_one_right (show (p + a * q) * (p - a * q) = 1 by linear_combination e)] at f2
  convert d using 1
  refine smul_right_injective _ a0 ?_
  beta_reduce
  linear_combination (norm := module) -(a • w085608) - (μ / 2) • f1 - (μ / 2) • f2

theorem w566575 (x y : w295602 n ℝ) : v337716 (x + y) = v337716 x + v337716 y := funext fun _ => ofReal_add _ _
theorem w669223 (x : w295602 n ℝ) : v337716 (-x) = -v337716 x := funext fun _ => ofReal_neg _
theorem w683127 (a : ℝ) (x : w295602 n ℝ) : v337716 (a • x) = (a : ℂ) • v337716 x := funext fun _ => ofReal_mul _ _
theorem w586911 {y : w295602 n ℝ} {e f h : w295602 n ℂ} {c : ℝ} {μ : ℤ} (hy : y ∈ w715738 L) (w160708 : B L e f = h) (he : B L h e = (2 : ℂ) • e)
    (hf : B L h f = -(2 : ℂ) • f) (w302158 : S w391106 e = (c : ℂ) • f) (sh : S w391106 h = -h) (ye : B L (v337716 y) e = (I * μ) • e)
    (w045498 : B L (v337716 y) f = -(I * μ) • f) (h0 : h ≠ 0) (c0 : c ≠ 0) (m0 : μ ≠ 0) : (μ : ℂ) ^ 2 = 1 ∧ 0 < c ∧ ∀ p q : ℝ, 0 < p →
      p ^ 2 - 4 * c * q ^ 2 = 1 → ∃ y' ∈ v202846 L y, v337716 y' = v337716 y + (μ * I / 2) • ((p - 1 : ℂ) • h - (2 * q : ℂ) • (e - (c : ℂ) • f)) := by
  have sf : S w391106 ((c : ℂ) • f) = e := by rw [← w302158, w566658]
  have m1 : (μ : ℂ) ^ 2 = 1 := by
    have := congrArg (· *ᵥ e) (w178239 hy)
    simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ← w532108, ye, map_smul, smul_smul, ← neg_smul] at this
    have := smul_left_injective ℂ (fun z : e = 0 => h0 (by rw [← w160708, z]; simp)) this
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0)) (by linear_combination -this + I * μ ^ 3 * I_sq)
  obtain ⟨u, hu⟩ := v029958 (x := e + (c : ℂ) • f) (by rw [map_add, w302158, sf, add_comm])
  obtain ⟨k, hk⟩ := v029958 (x := I • h) (by rw [w768669, sh, w527429]; simp)
  obtain ⟨w, hw⟩ := v029958 (x := (-2 * I) • (e - (c : ℂ) • f)) (by rw [w768669, map_sub, w302158, sf, w527429]; simp; module)
  have w621253 : B L f e = -h := by rw [v365672, w160708]
  have w766643 := (v365672 e h).trans (congrArg _ he)
  have w941228 := (v365672 f h).trans (congrArg _ hf)
  have w445233 := (v365672 e _).trans (congrArg _ ye)
  have w971534 := (v365672 f _).trans (congrArg _ w045498)
  have yh : B L (v337716 y) h = 0 := by rw [← w160708, w707046, ye, w045498]; simp
  have := w938564 (u := u) (k := k) (w := w) (c := c) (μ := μ / 2) hy (w369817 ?_) (w369817 ?_) (w369817 ?_) (w369817 ?_) (w369817 ?_)
    (fun z => smul_ne_zero I_ne_zero h0 (by rw [← hk, z]; rfl)) c0
  · refine ⟨m1, this.1, fun p q a b => ⟨_, this.2 p q a b, ?_⟩⟩
    simp only [w566575, w683127, hk, hw]
    push_cast; module
  all_goals simp only [w442634, w683127, w669223, hu, hk, hw, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, w160708, w621253,
    w766643, w941228, w445233, w971534, ye, w045498, yh, w346350]
  · rw [smul_zero]; rfl
  · module
  · push_cast; module
  · push_cast; module
  · have : (I * μ) ^ 2 = -1 := by rw [mul_pow, m1, I_sq, mul_one]
    linear_combination (norm := module) this • ((-2 * I) • (e - (c : ℂ) • f))

variable (L) in
def X (w : w295602 n ℂ) : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ := LinearMap.id + B L w + (2 : ℂ)⁻¹ • B L w ∘ₗ B L w
variable (L) in
def w685173 (w : w295602 n ℂ) : Prop := ∀ v, B L w (B L w (B L w v)) = 0
section
variable {w z v : w295602 n ℂ}
theorem v906502 (w v : w295602 n ℂ) : X L w v = v + B L w v + (2 : ℂ)⁻¹ • B L w (B L w v) := rfl
theorem w954561 (N : w685173 L w) (u v : w295602 n ℂ) : X L w (B L u v) = B L (X L w u) (X L w v) := by
  have d := w707046 (L := L) w
  simp only [v906502]
  unfold w685173 at N
  generalize B L w = D at *
  have a := N (B L u v)
  simp only [d, map_add] at a
  simp only [N, map_zero, LinearMap.zero_apply] at a
  have b := congrArg D a
  simp only [d, map_add, N, map_zero, LinearMap.zero_apply] at b
  simp only [d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) -((6 : ℂ)⁻¹ • a) - (24 : ℂ)⁻¹ • b
theorem v072212 (N : w685173 L w) (v : w295602 n ℂ) : X L w (X L (-w) v) = v := by
  simp only [v906502, map_add, map_neg, map_smul, LinearMap.neg_apply, N v, N (B L w v), map_zero]
  module
theorem w383450 (σ : w509195) (w v : w295602 n ℂ) : S σ (X L w v) = X L (S σ w) (S σ v) := by
  simp only [v906502, map_add, w768669, w474321, map_inv₀, map_ofNat]
theorem w389112 (h : B L z w = 0) (v : w295602 n ℂ) : B L z (X L w v) = X L w (B L z v) := by
  have : ∀ v, B L z (B L w v) = B L w (B L z v) := fun v => by rw [w707046, h]; simp
  simp only [v906502, map_add, map_smul, this]
theorem w598701 {W : Submodule ℂ (w295602 n ℂ)} (s : Lie.Sub L W) (a : w ∈ W) (b : v ∈ W) : X L w v ∈ W :=
  add_mem (add_mem b (s _ a _ b)) (W.smul_mem _ (s _ a _ (s _ a _ b)))
theorem w806799 (a : w231743 E w) (b : w231743 E v) : w231743 E (X L w v) :=
  (b.add (a.w059037 b)).add ((a.w059037 (a.w059037 b)).smul (inv_mem (ofNat_mem E 2)))
theorem w685173.smul (N : w685173 L w) (c : ℂ) : w685173 L (c • w) := fun v => by simp only [map_smul, LinearMap.smul_apply, N v, smul_zero]
theorem w685173.w391106 (N : w685173 L w) (σ : w509195) : w685173 L (S σ w) := fun v => by rw [← w233855 σ v, ← w474321, ← w474321, ← w474321, N, map_zero]
theorem w420133 {y : w295602 n ℝ} (h : y ∈ w715738 L) (e : B L (v337716 y) w = -I • w) : w685173 L w := fun v => by
  have k := w661537 (L := L) (v337716 y) w
  rw [show v926915 L (v337716 y) *ᵥ w = w by rw [v926915, smul_mulVec, ← w532108, e, smul_smul]; simp] at k
  have c := w906345 h
  unfold v692636 at c
  have := (v388482 (H := -v926915 L (v337716 y)) (W := ad L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  rw [w532108, w532108, w532108, mulVec_mulVec, mulVec_mulVec, ← pow_three', this, zero_mulVec]
end

section
variable {e f h v : w295602 n ℂ} {c x l : ℂ} (w160708 : B L e f = h) (hf : B L h f = -(2 : ℂ) • f) (hl : l * (1 - c * x ^ 2) = 1)
include w160708 hf hl
theorem w593734 (N : w685173 L f) {m : ℂ} (ev : B L e v = 0) (w573381 : B L h v = m • v) :
    ∃ t : ℂ, X L (x • e) (X L ((x * l * c) • f) v) = t • X L ((c * x) • f) (X L ((x * l) • e) v) := by
  have w : ∀ (a : ℂ) u, B L h u = a • u → B L h (B L f u) = (a - 2) • B L f u := fun a u k => by
    rw [w707046, hf, k, map_smul, map_smul, LinearMap.smul_apply]; module
  have s1 : B L e (B L f v) = m • v := by rw [w707046, w160708, w573381, ev, map_zero, add_zero]
  have s2 : B L e (B L f (B L f v)) = (2 * m - 2) • B L f v := by rw [w707046, w160708, w _ _ w573381, s1, map_smul]; module
  have w624511 : (3 * (m - 2)) • B L f (B L f v) = 0 := by
    rw [← map_zero (B L e), ← N v, w707046 e, w160708, w _ _ (w _ _ w573381), s2, map_smul]; module
  simp only [v906502, map_add, map_smul, LinearMap.smul_apply, ev, s1, s2, map_zero, smul_zero, add_zero]
  by_cases a : m = 2
  · exact ⟨l ^ 2, by subst a; match_scalars <;> grind⟩
  have w020316 := (smul_eq_zero.1 w624511).resolve_left (mul_ne_zero three_ne_zero (sub_ne_zero.2 a))
  rw [w020316, map_zero] at s2
  by_cases b : m = 1
  · exact ⟨l, by subst b; rw [w020316]; match_scalars <;> grind⟩
  have w617143 := (smul_eq_zero.1 s2.symm).resolve_left fun k => b (by linear_combination k / 2)
  rw [w617143, map_zero] at s1
  exact ⟨1, by simp only [w617143, ← s1, map_zero, smul_zero, add_zero, one_smul]⟩
theorem w362322 (he : B L h e = (2 : ℂ) • e) :
    X L (x • e) (X L ((x * l * c) • f) f) = (1 - c * x ^ 2) ^ 2 • X L ((c * x) • f) (X L ((x * l) • e) f) ∧
    X L ((c * x) • f) (X L ((x * l) • e) h) = (2 * l - 1) • h - (2 * (x * l)) • (e - c • f) := by
  have w621253 : B L f e = -h := by rw [v365672, w160708]
  have w766643 := (v365672 e h).trans (congrArg _ he)
  have w941228 := (v365672 f h).trans (congrArg _ hf)
  simp only [v906502, map_add, map_neg, map_smul, LinearMap.smul_apply, w160708, w621253, w766643, w941228, w346350, map_zero, smul_zero, add_zero, neg_zero]
  constructor <;> match_scalars <;> grind
end

theorem w214596 {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 t, p x) : ∃ q : ℚ, (q : ℝ) ≠ t ∧ p q := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨q, w087246, w105579⟩ := exists_rat_btwn d
  exact ⟨q, w087246.ne', e ⟨c.trans w087246, w105579⟩⟩
theorem w628094 {ι : Type} (T : Finset ι) (t κ : ι → ℝ) {t₀ w568087 : ℝ} (k : 0 < w568087) : ∃ s q : ℚ, 1 < w568087 * (s / (t₀ - q)) ^ 2 ∧
    ∀ σ ∈ T, t σ ≠ t₀ → |κ σ * (s / (t σ - q)) ^ 2| < 1 := by
  obtain ⟨s, s0, hs⟩ := w214596 (t := 0) (p := fun s => ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - t₀) ^ 2)
    ((eventually_all_finset T).2 fun σ _ => eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt (by fun_prop)
      continuousAt_const (by simpa using sq_pos_of_ne_zero (sub_ne_zero.2 d)))
  have a : ∀ᶠ q in 𝓝 t₀, (t₀ - q) ^ 2 < w568087 * s ^ 2 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    (by simpa using mul_pos k (sq_pos_of_ne_zero s0))
  have b : ∀ᶠ q in 𝓝 t₀, ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - q) ^ 2 := (eventually_all_finset T).2 fun σ m =>
    eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (hs σ m d)
  obtain ⟨q, q0, h1, h2⟩ := w214596 (a.and b)
  refine ⟨s, q, ?_, fun σ m d => ?_⟩
  · rwa [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero (sub_ne_zero.2 q0.symm))]
  · rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) (h2 σ m d))).2 (h2 σ m d)

end w581521.LT.A
