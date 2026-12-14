import P.M81986
import P.M73985

set_option autoImplicit false
noncomputable section
namespace w581521.w817237
open Matrix Complex w581521.L
open w926680 (w770535 v974390 w687699 w738794)

theorem w276030 (w292208 : w738794) (n : ℕ) (D : w063846) (hn : D.n ≤ n) : w399838.w059462.w373012 (8 * n + 4) D := fun x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := w992543 hx hy (c := 8 * n + 4) (by omega)
  have h := w915505 hy
  obtain ⟨N, m⟩ := w094086 h
  obtain ⟨N', m'⟩ := w094086 (w915505 hx)
  have e : ∀ v, w770535 D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, w770535 D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.v387518 x v).trans ?_, fun T p w744651 => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [v974390, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((w292208 D y hy).2.2.1 x hx).2.2.1, v974390, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t w744651, mul_nonneg n0 w744651]
  · obtain ⟨b, k, rfl⟩ := w217802 hx hy
    obtain ⟨A, B⟩ := m.w236842 h k
    rw [w258724 h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), v974390, e]
    refine (m.w596062 h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.w059037 v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩

theorem w811155 (w292208 : w738794) (n : ℕ) (D : w063846) (hn : D.n ≤ n) : w399838.w059462.w757551 (32 * (16 * (n + 1)) ^ 2) D := fun t y ⟨r, _, ty, hy⟩ => by
  have h := w915505 hy
  obtain ⟨N, m⟩ := w094086 h
  obtain ⟨β₀, w747348, w583709⟩ := w557745 (w396750 h) (LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id)
  refine ⟨_, (Submodule.finrank_mono (inf_le_left (b := LinearMap.eqLocus (t.map ofReal).mulVecLin .id))).trans (dim hy).le,
    fun o => Eq.trans (by rw [inf_eq_left.2 fun v _ => by simp [o]]) (dim hy), ?_⟩
  replace w747348 : ∀ ξ, ξ ∈ Set.range β₀ ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := w747348
  generalize Module.finrank ℂ ↥(LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id) = d
    at β₀ w747348 w583709 ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * (n + 1) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have K0 : 16 ≤ K := by linarith
  have K1 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have c0 : ((32 * (16 * (n + 1)) ^ 2 : ℕ) : ℝ) = 32 * K ^ 2 := by rw [hK]; push_cast; rfl
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℂ) →L[ℂ] w295602 D.n ℂ, ∀ a, β ((K : ℂ) • a) = β₀ a := ⟨(K : ℂ)⁻¹ • β₀, fun a => by
    rw [ContinuousLinearMap.smul_apply, map_smul, inv_smul_smul₀ K1]⟩
  have w510753 : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := fun ξ => Iff.trans
    ⟨fun ⟨a, e⟩ => ⟨(K : ℂ)⁻¹ • a, by rw [← hβ, smul_inv_smul₀ K1, e]⟩, fun ⟨a, e⟩ => ⟨_, (hβ a).trans e⟩⟩ (w747348 ξ)
  obtain ⟨R, w669257, w588463⟩ : ∃ R : (Fin d → ℂ) →+ w295602 D.n ℝ, (∀ a, w728383 D.L y (R a)) ∧ ∀ a, Lie.w596062 D.L y (R a) = β a :=
    ⟨AddMonoidHom.mk' (fun a i => (β a i).re) fun a b => by rw [map_add]; rfl,
      forall_and.1 fun a => w162302 (w504742 h ((w510753 _).1 ⟨a, rfl⟩).1)⟩
  have xj : ∀ {a b}, Lie.w596062 D.L y a = Lie.w596062 D.L y b → a = b := fun {a b} e => by rw [← w497102 y a, e, w497102]
  have w678882 : ∀ a, ‖a‖ ^ 2 ≤ 2 * K ^ 2 * N (R a) ^ 2 ∧ 16 * N (R a) ≤ ‖a‖ := fun a => by
    obtain ⟨a, rfl⟩ : ∃ a', a = (K : ℂ) • a' := ⟨_, (smul_inv_smul₀ K1 a).symm⟩
    obtain ⟨p, q⟩ := w583709 a
    rw [← hβ, ← w588463, m.w596062 h (w669257 _)] at p q
    rw [norm_smul, Complex.norm_of_nonneg (by linarith)]
    have l : 128 * (D.n : ℝ) ≤ K ^ 2 := by nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg K)],
      w705969 (by nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖a‖)])⟩
  have w355143 : ∀ a ∈ Metric.ball 0 1, N (R a) ≤ 1 / 4 := fun a ha => by linarith [(w678882 a).2, mem_ball_zero_iff.1 ha]
  refine ⟨β, fun a => w353116 D.L y (R a), w510753, fun a ha => ?_, ⟨by rw [map_zero]; exact (w328778 h).2.symm, fun x hx l => ?_⟩,
    fun a ha => ?_⟩
  · obtain ⟨k, d1⟩ := m.w942729 h (w669257 a) (w355143 a ha)
    have hx := (w648849 hy k).1
    have e := w835207 r.1.2 ty k
    rw [xj ((w334707 r.1.2 ty).symm.trans ((w588463 a).symm ▸ ((w510753 _).1 ⟨a, rfl⟩).2))] at e
    refine ⟨⟨hx, (w392670 k).2 e⟩, (w258724 h k).trans (w588463 a), fun b hb => ?_⟩
    obtain ⟨l1, w079641⟩ := m.w994276 h (w669257 b) (w355143 b hb) (w669257 a) (w355143 a ha)
    obtain ⟨w166225, w285968⟩ := w678882 (b - a)
    obtain ⟨N', m'⟩ := w094086 (w915505 hx)
    have s : N' (y - w353116 D.L y (R a)) ≤ 1 := (w705969 ((m'.sq _).trans (((w292208 D y hy).2.2.1 _ hx).2.2.1.symm.trans
      (m.sq _).symm)).le).trans (by linarith)
    have u := (m.v387518 (w353116 D.L y (R a)) (w353116 D.L y (R b) - w353116 D.L y (R a))).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show _ ≤ (2 : ℝ) by linarith) 4) (pow_le_pow_left₀ (apply_nonneg _ _) w079641 2) (sq_nonneg _) (by positivity))
    have v := (pow_le_pow_left₀ (apply_nonneg _ _) l1 2).trans ((m.sq _).trans_le ((m'.v387518 y _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) by linarith) 4) (sq_nonneg _))))
    rw [← map_sub] at u v
    rw [← m'.sq] at u
    rw [c0, norm_sub_rev, show v974390 D _ _ = _ from (m'.sq _).symm]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg K)],
      by nlinarith [pow_le_pow_left₀ (by positivity) w285968 2]⟩
  · obtain ⟨b, k, rfl⟩ := w217802 hx.1 hy
    rw [c0, show v974390 D _ _ = _ from (m.sq _).symm] at l
    have d0 := apply_nonneg N (w353116 D.L y b - y)
    have d1 : N (w353116 D.L y b - y) ≤ 1 := w705969 (by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K ^ 2 by nlinarith) (sq_nonneg
      (N (w353116 D.L y b - y)))])
    have tb : t *ᵥ b = b := sub_eq_zero.1 (m.z _ (by
      have e := w835207 r.1.2 ty k
      have e' := (w392670 (z := y) k).1 rfl
      have p : w728383 D.L y (t *ᵥ b) := by
        have := congrArg (t *ᵥ ·) (w936305.1 k.1)
        simp only [w954675.w059037 r.1.2, ty, mulVec_neg] at this
        exact w936305.2 this
      have a := m.w059037 (t *ᵥ b - b) (w353116 D.L y b - y)
      rw [show ad D.L ℝ (t *ᵥ b - b) *ᵥ (w353116 D.L y b - y) = (-2 : ℝ) • ad D.L ℝ (t *ᵥ b - b) *ᵥ y by
        simp only [hx.2, w550753, sub_mulVec, mulVec_sub, add_mulVec, one_mulVec] at e e' ⊢
        linear_combination (norm := module) e' - e, map_smul_eq_mul, norm_neg, Real.norm_two,
        (m.pp _ (by rw [w728383, mulVec_sub, p, k.1, neg_sub_neg, neg_sub])).1] at a
      nlinarith [apply_nonneg N (t *ᵥ b - b)]))
    obtain ⟨a, e⟩ := (w510753 _).2 ⟨w347431 (w916007 k.1), by rw [w334707 r.1.2 ty, tb]⟩
    obtain rfl := xj ((w588463 a).trans e)
    refine ⟨a, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ((w678882 a).1.trans_lt ?_)), rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (m.w236842 h k).2 2) (sq_nonneg K),
      mul_nonneg (sq_nonneg K) (sq_nonneg (N (w353116 D.L y (R a) - y)))]
  · have e := w835207 (w582246 h.1) w805931 (m.w942729 h (w669257 a) (w355143 a ha)).1
    rw [w669257 a, ← map_neg] at e
    exact ((w392670 (m.w942729 h (w669257 _) (w355143 _ (by simpa using ha))).1).2 e).symm

end w581521.w817237

theorem w399838.w059462.w623941.w597550 (w292208 : w581521.w926680.w738794) : w399838.w059462.w119097 := fun n R h =>
  ⟨le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h, by nlinarith, 8 * n + 4, by nlinarith, 32 * (16 * (n + 1)) ^ 2, by nlinarith, by omega,
    fun D l => ⟨w581521.w817237.w276030 w292208 n D l, w581521.w817237.w811155 w292208 n D l⟩⟩
