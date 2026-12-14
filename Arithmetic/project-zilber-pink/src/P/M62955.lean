import P.M96892
import P.M20819

set_option autoImplicit false
noncomputable section
namespace w581521.v783488.w309628
open Matrix Complex Filter Topology Metric w174642.B w581521.v783488.w851393 w581521.v783488.w712746 w581521.v783488.w690583 w810138.w468798 w228282.w468798

lemma w747341 {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : w295602 n ℝ →ₗ[ℝ] w295602 n ℝ →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let g := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ f)
  ⟨‖g‖ + 1, by positivity, fun x y => (g.le_opNorm₂ x y).trans (by gcongr; exact (lt_add_one _).le)⟩

lemma w201113 {n : ℕ} {Q : w427199 n ℝ} (h : Q.PosDef) : ∃ s : ℝ, 0 < s ∧ ∀ x, s * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  obtain ⟨s, s0, hs⟩ := (w174642.w787126.v439092 (X := ℝ) (V := w295602 n ℝ) (E := {q | q.2 ⬝ᵥ Q *ᵥ q.2 ≤ q.1 * ‖q.2‖ ^ 2})
    (isClosed_le (continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)) (by fun_prop))
    (fun x v s h => by
      change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ x * ‖s • v‖ ^ 2
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, mul_left_comm, pow_two s]
      exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)) (x₀ := 0)
    fun u k => by_contra fun u0 => (h.dotProduct_mulVec_pos u0).not_ge (le_of_le_of_eq k (zero_mul _))).exists_gt
  refine ⟨s, s0, fun x => (le_total _ _).elim id fun k => ?_⟩
  rw [hs x k]; simp

section
variable {n : ℕ} {L : w148367 n} {J : w295602 n ℝ} (w513829 : J ∈ w715738 L)
lemma w814752 (L : w148367 n) : ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖ad L ℝ x *ᵥ y‖ ≤ C * ‖x‖ * ‖y‖ :=
  w747341 (toLin'.toLinearMap ∘ₗ w447472 L ℝ)
variable (L J) in
def w530770 : w295602 n ℝ →ₗ[ℝ] w295602 n ℝ →ₗ[ℝ] ℝ := toBilin' (Lie.w814766 L J)
lemma w360990 (x y : w295602 n ℝ) : w530770 L J x y = x ⬝ᵥ Lie.w814766 L J *ᵥ y := toBilin'_apply' _ _ _
lemma v054334 {b : w295602 n ℝ} (h : b ∈ Lie.v142819 L J) :
    Lie.w389865 L J b - ad L ℝ b *ᵥ Lie.w389865 L J b = J + ad L ℝ b *ᵥ J := by
  have : (1 - ad L ℝ b) *ᵥ Lie.w389865 L J b = (1 + ad L ℝ b) *ᵥ J := by
    rw [Lie.w389865, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (v791575 h).isUnit]
  rwa [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
lemma w758509 (s : ℝ) (x y : w295602 n ℝ) : ad L ℝ (s • x) *ᵥ y = s • ad L ℝ x *ᵥ y := by
  rw [w945512, map_smul, smul_mulVec, ← w945512]
include w513829
lemma w568550 (x y : w295602 n ℝ) : w530770 L J x y = w530770 L J y x := by
  rw [w360990, w360990, dotProduct_mulVec, ← mulVec_transpose, show (Lie.w814766 L J)ᵀ = Lie.w814766 L J from w513829.2.1, dotProduct_comm]
lemma w683163 {b : w295602 n ℝ} (h : b ∈ Lie.pp L J) (x y : w295602 n ℝ) : w530770 L J (ad L ℝ b *ᵥ x) y = w530770 L J x (ad L ℝ b *ᵥ y) := by
  rw [w360990, w360990, mulVec_mulVec, ← sym w513829 h, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
lemma w860666 {b : w295602 n ℝ} (h : b ∈ Lie.v142819 L J) (x : w295602 n ℝ) : w530770 L J (ad L ℝ b *ᵥ x) (ad L ℝ b *ᵥ x) ≤ w530770 L J x x := by
  have : 0 ≤ x ⬝ᵥ _ *ᵥ x := h.2.posSemidef.dotProduct_mulVec_nonneg x
  rwa [← mulVec_mulVec, ← w360990, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, map_sub, ← w683163 w513829 h.1, sub_nonneg] at this

theorem up (w236842 : Bornology.IsBounded (Lie.v142819 L J)) : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.v142819 L J, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (1 + ε) • b ∈ Lie.v142819 L J → ε * ‖Lie.w389865 L J b‖ ≤ C := by
  obtain ⟨R, w669257, hR⟩ := w236842.exists_pos_norm_le
  obtain ⟨s, s0, hs⟩ := w201113 w513829.2
  obtain ⟨A, w160042, hA⟩ := w814752 L
  obtain ⟨B, w858269, hB⟩ := w747341 (w530770 L J)
  refine ⟨2 * (B * (‖J‖ + A * R * ‖J‖ + 1)) / s, by positivity, fun b hb ε e0 e1 h => ?_⟩
  have e := v054334 hb
  generalize Lie.w389865 L J b = y at *
  have j : ‖J + ad L ℝ b *ᵥ J‖ ≤ ‖J‖ + A * R * ‖J‖ + 1 := (norm_add_le _ _).trans
    ((add_le_add le_rfl ((hA _ _).trans (by gcongr; exact hR b hb))).trans (lt_add_one _).le)
  have w674330 := w860666 w513829 h y
  have w399631 : 0 ≤ w530770 L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (w360990 _ _).symm ▸ w513829.2.posSemidef.dotProduct_mulVec_nonneg _
  have w514551 := ((le_abs_self _).trans (hB y _)).trans (mul_le_mul_of_nonneg_left j (by positivity))
  have w532452 : s * ‖y‖ ^ 2 ≤ w530770 L J y y := (w360990 y y).symm ▸ hs y
  rw [← e] at w514551
  simp only [w758509, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    w568550 w513829 (ad L ℝ b *ᵥ y) y] at w674330 w399631 w514551
  rw [le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * (‖J‖ + A * R * ‖J‖ + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left w514551 (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left w532452 e0.le,
    mul_le_mul_of_nonneg_left e1 p]

theorem w807418 (fr : Lie.w846000) : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Lie.v142819 L J, ∀ ε : ℝ, 0 < ε → ε * ‖Lie.w389865 L J b‖ < c →
    (1 + ε) • b ∈ Lie.v142819 L J := by
  obtain ⟨s, s0, hs⟩ := w201113 w513829.2
  obtain ⟨A, w160042, hA⟩ := w747341 ((toLin'.toLinearMap ∘ₗ w447472 L ℝ) ∘ₗ
    ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))).mulVecLin)
  obtain ⟨B, w858269, hB⟩ := w747341 (w530770 L J)
  refine ⟨s / (2 * A * B), by positivity, fun b hb ε e0 h => ?_⟩
  obtain ⟨m, t, c, f, k, -⟩ := fr n L J w513829 _ (Submodule.smul_mem _ (1 + ε) hb.1)
  refine k.2 fun a => not_le.1 fun t1 => ?_
  obtain ⟨-, c0, cp, w915672⟩ := f.pos a
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at w915672
  have w942729 : ∀ x, (∀ a', a' ≠ a → ad L ℝ (c a') *ᵥ x = 0) → (1 + ε) • ad L ℝ b *ᵥ x = t a • ad L ℝ (c a) *ᵥ x :=
    fun x hx => by
      rw [← w758509, f.sum, w945512, map_sum, sum_mulVec, Finset.sum_eq_single a (fun a' _ e => by
        rw [← w945512, w758509, hx a' e, smul_zero]) (fun e => (e (Finset.mem_univ a)).elim), ← w945512, w758509]
  obtain ⟨e, he⟩ : ∃ e, e = ad L ℝ (c a) *ᵥ J + ad L ℝ (c a) *ᵥ ad L ℝ (c a) *ᵥ J := ⟨_, rfl⟩
  have e1 : ad L ℝ (c a) *ᵥ e = e := by rw [he, mulVec_add, w915672, add_comm]
  have e2 := w942729 e fun a' d => by
    have u : ad L ℝ (c a') *ᵥ ad L ℝ (c a) *ᵥ J = 0 := (f.w358304 a' a d).2
    have := w343292 (L := L) (c a') (c a)
    rw [show ad L ℝ (c a') *ᵥ c a = 0 from (f.w358304 a' a d).1, w945512, map_zero, eq_comm, sub_eq_zero] at this
    rw [he, mulVec_add, u, mulVec_mulVec, this, ← mulVec_mulVec, u, mulVec_zero, add_zero]
  have w694113 : w530770 L J e e = 2 * w530770 L J J e := by
    conv_lhs => congr; rw [he]
    rw [map_add, LinearMap.add_apply, w683163 w513829 cp, w683163 w513829 cp, w683163 w513829 cp, e1, e1, two_mul]
  have w033666 : ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))) *ᵥ e = c a := by
    have w456816 : ∀ x, (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ ad L ℝ (c a) *ᵥ x =
        -(ad L ℝ (c a) *ᵥ (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ x) := fun x => by
      rw [mulVec_mulVec, w754977 w513829 cp, neg_mulVec, mulVec_mulVec]
    have z : ad L ℝ J *ᵥ J = 0 := by linear_combination (norm := module) (2 : ℝ)⁻¹ • w605519 (L := L) J J
    have w737277 : (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ J = J := by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero]
    rw [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, he, mulVec_add, w456816, w456816, w456816, w737277, mulVec_neg, neg_neg,
      add_sub_add_right_eq_sub, sub_neg_eq_add, mulVec_add, w605519 (c a), mulVec_neg, w189615.1 cp]
    module
  have n0 : 0 < ‖e‖ := norm_pos_iff.2 fun z => c0 (by rw [← w033666, z, mulVec_zero])
  have n1 : 1 ≤ A * ‖e‖ := le_of_mul_le_mul_right (by
    have := hA e e
    change ‖ad L ℝ (_ *ᵥ e) *ᵥ e‖ ≤ _ at this
    rw [w033666, e1] at this
    rwa [one_mul]) n0
  rw [e1] at e2
  have w674330 := w860666 w513829 hb ((1 + ε) • e)
  have w399631 := congrArg (fun x => w530770 L J x ((1 + ε) • e)) (v054334 hb)
  have w514551 := hB (Lie.w389865 L J b) e
  have w532452 : s * ‖e‖ ^ 2 ≤ w530770 L J e e := (w360990 e e).symm ▸ hs e
  rw [mulVec_smul, e2] at w674330
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, w683163 w513829 hb.1, mulVec_smul, e2] at w399631
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at w674330 w399631
  generalize Lie.w389865 L J b = y at *
  have p : 0 < w530770 L J e e := lt_of_lt_of_le (by positivity) w532452
  have w823203 : t a * t a ≤ (1 + ε) * (1 + ε) := le_of_mul_le_mul_right (by linarith) p
  have t2 : t a ≤ 1 + ε := by nlinarith
  have w760360 : (1 + ε - t a) * w530770 L J y e ≤ ε * (B * ‖y‖ * ‖e‖) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul (by linarith) w514551 (abs_nonneg _) e0.le)
  have w852352 : s * ‖e‖ ≤ 2 * (ε * (B * ‖y‖)) := le_of_mul_le_mul_right (by nlinarith) n0
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_left w852352 w160042.le, mul_le_mul_of_nonneg_left n1 s0.le]
end

variable {D : w063846} (c : w122178 D)
lemma left : ∃ F : w295602 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, (∀ v, F (c.B *ᵥ v) = v) ∧ ∀ y ∈ D.X, F (D.co D.y₀ y) = c.cd y := by
  obtain ⟨F, hF⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  exact ⟨F, LinearMap.congr_fun hF, fun y h => by rw [← (c.bij.2 y h).2.2]; exact LinearMap.congr_fun hF _⟩
lemma w929001 {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v h).1).2.2, (c.bij.1 v h).2]

theorem w499379 (w088230 : w005369) (f : w295602 D.n ℝ → ℂ) : D.w750543 f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨F, -, hF⟩ := left c
  refine ⟨fun ⟨φ, a, b⟩ => w088230 _ _ _ c.op.1 ((a.comp (fun v _ => (v957874 c.B.mulVecLin v).differentiableAt.differentiableWithinAt)
    fun v h => ⟨_, (c.bij.1 v h).1, w929001 c h⟩).congr fun v h => (b _ (c.bij.1 v h).1).trans (congrArg φ (w929001 c h))),
    fun h => ⟨fun ξ => f (c.pt (F ξ)), ?_, fun y hy => by beta_reduce; rw [hF y hy, (c.bij.2 y hy).2.1]⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ((h _ (c.bij.2 y hy).1).comp_of_eq (v957874 F _) (hF y hy)).differentiableAt.differentiableWithinAt

variable (hc : Lie.w725101) (ce : Lie.w264051)
include hc ce
lemma v407895 {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : w567187 _ (c.B *ᵥ v) ∈ Lie.v142819 D.L D.y₀ ∧
    c.pt v = Lie.w389865 D.L D.y₀ (w567187 _ (c.B *ᵥ v)) := by
  obtain ⟨b, hb, e1, e2⟩ := v477196 hc ce w347119 (c.bij.1 v h).1
  rw [← w929001 c h, e2, Lie.w596062, w419120]
  exact ⟨hb, e1⟩
lemma w506945 {v : Fin c.N → ℂ} (h : w567187 _ (c.B *ᵥ v) ∈ Lie.v142819 D.L D.y₀) : v ∈ c.Ω := by
  have m := c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)
  exact c.op.2.2.2.1 (m.2.2.trans (((ce D _ w347119).2.2 _ h).1.trans (w368919 (by
    rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact w736555 D.mem _)).2)) ▸ m.1

theorem w102182 : w463224 c.Ω fun v => ‖c.pt v‖ := by
  obtain ⟨C, C0, h⟩ := up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, w669257, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨C * (R + 1), 1, by positivity, fun v r p q s => ?_⟩
  have m := s (mem_ball_self p)
  have := h _ (v407895 c hc ce m).1 (r / (R + 1)) (by positivity) ((div_le_self p.le (by linarith)).trans q) (by
    rw [← map_smul, ← mulVec_smul]
    refine (v407895 c hc ce (s ?_)).1
    rw [add_smul, one_smul, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((hR v m).trans_lt (lt_add_one R)) p)
  beta_reduce
  rwa [(v407895 c hc ce m).2, pow_one, ← div_eq_mul_inv, le_div_iff₀' p, ← div_le_iff₀ (by positivity), ← div_mul_eq_mul_div]

theorem w570589 (fr : Lie.w846000) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω := by
  obtain ⟨a, a0, h⟩ := w807418 D.mem fr
  obtain ⟨r, w575353, s⟩ := Metric.isOpen_iff.1 c.op.1 0 (w506945 c hc ce (by
    rw [mulVec_zero, map_zero]
    exact w868140 D.mem))
  refine ⟨min (r * a / (1 + a)) 1, by positivity, min_le_right _ _, fun v m x hx => ?_⟩
  have n := norm_nonneg (c.pt v)
  obtain ⟨ε, he⟩ : ∃ ε, ε = a / (1 + ‖c.pt v‖) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : ε ≤ a := he ▸ div_le_self a0.le (by linarith)
  have m1 : (1 + ε) • v ∈ c.Ω := w506945 c hc ce (by
    rw [mulVec_smul, map_smul]
    refine h _ (v407895 c hc ce m).1 ε e0 ?_
    rw [← (v407895 c hc ce m).2, he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) a0)
  have w066881 : ((1 + ε) / ε) • (x - v) ∈ c.Ω := s (by
    have := (mem_ball_iff_norm.1 hx).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [div_right_comm, mul_div_assoc, ← he, lt_div_iff₀' (by positivity)] at this
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ e0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt this)
  have := c.op.2.1 m1 w066881 (show 0 ≤ (1 + ε)⁻¹ by positivity) (show 0 ≤ ε / (1 + ε) by positivity) (by field_simp)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), div_mul_div_cancel₀ (by positivity), div_self e0.ne',
    one_smul, one_smul, add_sub_cancel] at this

omit c in
theorem w480093 (w088230 : w005369) (w303567 : w946119) : w964983.w615300 := fun D β m a => by
  obtain ⟨c⟩ := ex hc ce w088230 D
  obtain ⟨F, -, hF⟩ := left c
  obtain ⟨C, k, h⟩ := (w102182 c hc ce).w578634 w303567 c.op.2.1 c.op.1 (β := fun u => F (D.co D.y₀ (β u)))
    (fun u hu => ((v957874 F _).comp (a u hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by beta_reduce; rw [hF _ (m hu)]; exact (c.bij.2 _ (m hu)).1
  exact ⟨C, k, fun u hu => by have := h u hu; rwa [hF _ (m hu), (c.bij.2 _ (m hu)).2.1] at this⟩

omit c in
theorem v144078 (fr : Lie.w846000) (w088230 : w005369) : v824674 := fun D c => by
  obtain ⟨δ, d0, d1, hδ⟩ := w570589 c hc ce fr
  obtain ⟨R, -, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨{ carrier := {F | AnalyticOnNhd ℂ F c.Ω ∧ w463224 c.Ω fun v => ‖F v‖}
            mul_mem' := fun a b => ⟨a.1.mul b.1, (a.2.mul b.2 fun _ => norm_nonneg _).mono fun _ _ => norm_mul_le _ _⟩
            add_mem' := fun a b => ⟨a.1.add b.1, (a.2.add b.2).mono fun _ _ => norm_add_le _ _⟩
            algebraMap_mem' := fun s => ⟨analyticOnNhd_const, w463224.const ‖s‖⟩ }, fun F => ?_, fun F h z =>
    ⟨fun v m => ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (h.1.fderiv v m),
      h.2.v187407 c.op.1 h.1.differentiableOn z⟩, fun p => ⟨fun v _ => v957874 (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p) v,
      (w463224.const R).mono fun v m => (norm_le_pi_norm v p).trans (hR v m)⟩, w499379 c w088230⟩
  have e : Set.EqOn F (fun v => F (c.cd (c.pt v))) c.Ω := fun v m => congrArg F (c.bij.1 v m).2.symm
  refine and_congr ((analyticOnNhd_congr c.op.1 e).trans (w499379 c w088230 fun y => F (c.cd y)).symm)
    ⟨fun ⟨C, k, _, h⟩ => ⟨C * δ⁻¹ ^ k, k, fun y hy => ?_⟩, fun ⟨C, k, h⟩ =>
      ((w463224.const C).mul (((w463224.const 1).add (w102182 c hc ce)).pow (fun _ => by positivity) k) fun _ => by positivity).mono
        fun v m => (congrArg _ (e m)).trans_le (h _ (c.bij.1 v m).1)⟩
  have n := norm_nonneg (c.pt (c.cd y))
  have := h _ _ (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (hδ _ (c.bij.2 y hy).1)
  rwa [inv_div, div_eq_mul_inv, mul_comm _ δ⁻¹, mul_pow, ← mul_assoc, (c.bij.2 y hy).2.1] at this

end w581521.v783488.w309628
