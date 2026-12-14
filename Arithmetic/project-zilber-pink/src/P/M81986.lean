import P.M39948
import P.M15518

set_option autoImplicit false
noncomputable section
namespace w581521.w817237
open Matrix Complex w581521.L
open w926680 (w770535 v974390 w738794 w786125)

section
variable {n : ℕ} {L : w148367 n} {y b b' : w295602 n ℝ} {N : Seminorm ℝ (w295602 n ℝ)} {t : w427199 n ℝ}
theorem w536022.w942729 (m : w536022 L y N) (h : y ∈ w715738 L) (p : w728383 L y b) (l : N b ≤ 1 / 4) : b ∈ w283160 L y ∧ N (w353116 L y b - y) ≤ 2 / 3 := by
  have q : (w814766 L y)ᵀ = w814766 L y := (w396750 h).1
  have k : b ∈ w283160 L y := ⟨p, PosDef.of_dotProduct_mulVec_pos (show (w814766 L y * (1 - ad L ℝ b))ᵀ = _ by
    rw [mul_sub, mul_one, transpose_sub, transpose_mul, q, p.sym h]) fun v z => by
      have a := lt_of_not_ge fun o => z (m.z v o)
      have c := mul_le_mul_of_nonneg_left ((m.w059037 b v).trans (mul_le_mul_of_nonneg_right l a.le)) a.le
      rw [star_trivial, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, dotProduct_sub, ← m.sq]
      nlinarith [(abs_le.1 (m.cs v (ad L ℝ b *ᵥ v))).2]⟩
  have a := map_add_le_add N ((2 : ℝ) • ad L ℝ b *ᵥ y) (ad L ℝ b *ᵥ (w353116 L y b - y))
  rw [← eq_add_of_sub_eq (w792183 k), map_smul_eq_mul, Real.norm_two, (m.pp b p).1] at a
  exact ⟨k, by linarith [(m.w059037 b (w353116 L y b - y)).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))]⟩
theorem w536022.w994276 (m : w536022 L y N) (h : y ∈ w715738 L) (p : w728383 L y b) (l : N b ≤ 1 / 4) (p' : w728383 L y b') (l' : N b' ≤ 1 / 4) :
    N (b - b') ≤ N (w353116 L y b - w353116 L y b') ∧ N (w353116 L y b - w353116 L y b') ≤ 4 * N (b - b') := by
  obtain ⟨k', d'⟩ := m.w942729 h p' l'
  have e : w353116 L y b - w353116 L y b' - ad L ℝ b *ᵥ (w353116 L y b - w353116 L y b') =
      (2 : ℝ) • ad L ℝ (b - b') *ᵥ y + ad L ℝ (b - b') *ᵥ (w353116 L y b' - y) := by
    have a := w792183 (m.w942729 h p l).1
    have a' := w792183 k'
    simp only [w550753, sub_mulVec, mulVec_sub] at a a' ⊢
    linear_combination (norm := module) a - a'
  have a0 : N ((2 : ℝ) • ad L ℝ (b - b') *ᵥ y) = 2 * N (b - b') := by
    rw [map_smul_eq_mul, Real.norm_two, (m.pp _ (by rw [w728383, mulVec_sub, p, p', neg_sub_neg, neg_sub])).1]
  have a1 := (m.w059037 (b - b') _).trans (mul_le_mul_of_nonneg_left d' (apply_nonneg _ _))
  have a2 := (m.w059037 b (w353116 L y b - w353116 L y b')).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))
  generalize w353116 L y b - w353116 L y b' = u, (2 : ℝ) • ad L ℝ (b - b') *ᵥ y = v, ad L ℝ (b - b') *ᵥ (w353116 L y b' - y) = w at *
  have a3 := map_add_le_add N (v + w) (ad L ℝ b *ᵥ u)
  have w560602 := map_sub_le_add N (u - ad L ℝ b *ᵥ u) w
  rw [← eq_add_of_sub_eq e] at a3
  rw [sub_eq_of_eq_add e] at w560602
  constructor <;> linarith [map_add_le_add N v w, map_sub_le_add N u (ad L ℝ b *ᵥ u), apply_nonneg N (b - b')]
theorem w334707 (a : w954675 L t) (e : t *ᵥ y = y) : t.map ofReal *ᵥ Lie.w596062 L y b = Lie.w596062 L y (t *ᵥ b) := by
  rw [Lie.w596062, Lie.w596062, Lie.w059037, Lie.w059037, mulVec_add, mulVec_smul, ← w801708, ← w801708, a.w059037, e]
theorem w835207 (a : w954675 L t) (e : t *ᵥ y = y) (k : b ∈ w283160 L y) :
    (1 - ad L ℝ (t *ᵥ b)) *ᵥ t *ᵥ w353116 L y b = (1 + ad L ℝ (t *ᵥ b)) *ᵥ y := by
  have := congrArg (t *ᵥ ·) ((w392670 (z := y) k).1 rfl)
  simpa only [sub_mulVec, add_mulVec, one_mulVec, mulVec_sub, mulVec_add, a.w059037, e] using this
end

theorem dim {D : w063846} {y : w295602 D.n ℝ} (hy : y ∈ D.X) : Module.finrank ℂ (LinearMap.eqLocus (D.pm y).mulVecLin .id) = W.v426578 D := by
  have h := w915505 hy
  let E : LinearMap.eqLocus (D.pm y).mulVecLin .id ≃ₗ[ℝ] D.pp y := {
    toFun := fun w => ⟨fun i => (w.1 i).re, (w925571 h).2 (w162302 (w504742 h w.2)).1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun r w => Subtype.ext (funext fun i => smul_re r (w.1 i))
    invFun := fun b => ⟨Lie.w596062 D.L y b, w347431 (w916007 ((w925571 h).1 b.2))⟩
    left_inv := fun w => Subtype.ext (w162302 (w504742 h w.2)).2
    right_inv := fun b => Subtype.ext (w497102 y b) }
  have a : _ = (ad D.L ℝ y).rank := (Module.finrank_mul_finrank ℝ ℂ _).trans E.finrank_eq
  obtain ⟨Y, -, -, e⟩ := (w764984 _ D.L _ D.mem).2.2.2.2.2.1 y hy
  have i := w755093 (ad D.L ℝ Y)
  have r := congrArg (fun z => (ad D.L ℝ z).rank) e
  simp only [(w206903 Y).w819044 i, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse i),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)] at r
  rw [finrank_real_complex, r] at a
  rw [W.v426578, w293545, ← a, Nat.mul_div_cancel_left _ two_pos]

theorem w562521 (w292208 : w738794) : w786125 := fun n => ⟨32 * (16 * (n + 1)) ^ 2, by positivity, fun D hn t y ⟨r, _, ty, hy⟩ => by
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
    exact ((w392670 (m.w942729 h (w669257 _) (w355143 _ (by simpa using ha))).1).2 e).symm⟩
end w581521.w817237
