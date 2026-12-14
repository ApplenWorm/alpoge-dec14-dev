import P.M19091
import P.M02019
import P.M86979
import P.M84225

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w417231
open Matrix Complex Metric w581521.L w581521.Z.w384949
open w581521.w964983 (w379299)
open w581521.v783488 (w122178)
open w581521.w926680 (w871141)
open w810138.F (v343061)
local notation "w250094" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : w063846}
theorem w603114 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (c : w122178 D) (_ : D.n ≤ w608293) (_ : c.N ≤ w608293) (w557745 : w399838.w764516.w149165 D w608293 c) (hS : ∀ g, w379299 D g → ∀ i j,
    |g i j| ≤ w608293 * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ w608293 * (1 + ‖g *ᵥ D.y₀‖)) (hB : ∀ i j, ‖c.B i j‖ ≤ w608293) :
    ∃ k ≤ w399838.A 30 w608293, w399838.w693945.w236842 (fun _ : True => w190154 c) k := by
  obtain ⟨Φ, T, ε0, K0, w976041, w050304, w596585, w671042⟩ := w557745
  have : w608293 ≤ w608293 := le_rfl
  obtain ⟨k, w456038, hk⟩ := w399838.w693945.w818637 (4 * w250094 ^ 2 + 2 * (D.n * (w608293 * w250094) * (D.n * (D.n * (2 * w250094 ^ 2) + 1) ^ D.n * (w608293 * w250094))) *
    (4 * w250094 ^ 2) * (w608293 + w608293 * w250094) + D.n * (D.n.factorial * w250094 ^ D.n) * (D.n * (w608293 * w250094) * (c.N * w608293 *
      (w250094 * (c.N * (c.N.factorial * (6 * w250094) ^ c.N) * D.n)))))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hk
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at w456038
  refine ⟨k, w456038.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun κ _ θ V y E Y m a E2 h w223984 w590009 w544947 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have w926895 : 1 ≤ E := one_le_two.trans E2
  have w465394 : 0 < E := one_pos.trans_le w926895
  have w492572 : 0 < E ^ k := pow_pos w465394 k
  generalize E ^ k = W at hk w492572 ⊢
  obtain ⟨g, g', w425014, ra', e, hg⟩ := w568519 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ (w608293 : ℝ) * E ∧ ‖g'.map ofReal i j‖ ≤ (w608293 : ℝ) * E := fun i j => by
    have s := hS g w425014 i j
    have t := mul_le_mul (le_refl (w608293 : ℝ)) w223984 (by positivity) K0.le
    rw [hg, inv_eq_right_inv e] at s
    exact ⟨(norm_real _).trans_le (s.1.trans t), (norm_real _).trans_le (s.2.trans t)⟩
  choose G q μ hc using fun l => (ha l).2.2
  have hT : ((Y : ℝ) + 1) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) w590009 2
  obtain ⟨P, w568150, w190416⟩ := w265711 (V := V) (y := y) (fun l => w197635 (hc l) hT l) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at w568150 w190416
  have w279730 := (w889322.const (by positivity) fun i j => (gb i j).2).mul ((w568150.mono (K' := (D.n * (2 * E ^ 2) + 1) ^ D.n)
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity)) w544947))).mul (w889322.const (by positivity) fun i j => (gb i j).1))
  have eA : ∀ w : Fin m → ℂ, g'.map ofReal * ((∑ l, (w l * μ l) • ad D.L ℂ fun i => (a l i : ℂ)) * g.map ofReal) =
      ad D.L ℂ (g'.map ofReal *ᵥ ∑ l, (w l * μ l) • fun i => (a l i : ℂ)) := fun w => by
    rw [w954675.w819044 (w731153 ra'.1).2 (w310978 e'), w963047, mul_assoc]
    simp only [w758509]
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero, w310978 e', eA] at w279730
  have w669257 := w279730.w236842.1
  generalize D.n * ((w608293 : ℝ) * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * ((w608293 : ℝ) * E)) = R at w279730 hk w669257
  obtain ⟨i₀, I₀, u1, w780697, w991243⟩ := hu g w425014 hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => v343061 θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 w991243
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v w573381 => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (v343061 θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (w780697 v w573381).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * (w608293 : ℝ)⁻¹⁻¹ := by positivity
  have w823203 : 0 ≤ (w608293 : ℝ) * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, w513829⟩ : ∃ J : ℝ, J = D.n * ((w608293 : ℝ) * E) * (c.N * (w608293 : ℝ) * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have w847787 : 0 ≤ J := by rw [w513829]; positivity
  have w748634 : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * (w608293 : ℝ)⁻¹⁻¹ + (w608293 : ℝ) * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [w513829, inv_inv]; ring) hk
  obtain ⟨c1, c2, w915672⟩ := v387518 w279730 (by positivity) ε0 K0 w976041 w050304 (inv_pos.2 w465394) u1.differentiableOn w492572 (by rw [inv_inv]; linarith only [hk, t2, w823203, w748634])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, w823203, w748634]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, w748634])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : w295602 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(w596585 _).1, hΛ] at w915672
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact w234091.Ab.w232268 h.1 x
    have p2 := w234091.Ab.w595873 ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have w042049 : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(w596585 _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, w310978 e, one_mulVec]
    have w747348 := w388355 (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have w583709 := w388355 K0.le hB (T (g'.map ofReal *ᵥ ξ))
    have w462446 := w658785 w926895 u1.differentiableOn ub w991243 (T (g'.map ofReal *ᵥ ξ))
    rw [w042049, Fintype.card_fin] at w747348
    rw [Fintype.card_fin] at w583709
    rw [hΛ] at w462446
    exact (w747348.trans (mul_le_mul_of_nonneg_left (w583709.trans (mul_le_mul_of_nonneg_left w462446 (by positivity))) (by positivity))).trans_eq
      (by rw [w513829]; ring)
  obtain ⟨I', hI⟩ := w101089 _ (w301751 h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.w457948 V y : ℝ) ≤ D.n := Nat.cast_le.2 ((w301751 h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (v688623 (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', w544947,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q w828684 hz => ?_⟩
  · obtain ⟨ξ, x1, w838305, w862646⟩ := hI τ
    obtain ⟨w, w247127, w187560⟩ := v812463 w926895 w544947 (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 w492572))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((w915672 w).trans (congrArg Λ w247127))).trans w838305), w187560.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (w862646.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) w847787)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, w823203]) (norm_nonneg τ)
  obtain ⟨w617143, w020316, w209388⟩ := c1 _ hz
  obtain ⟨α, N, n1, w570428, w074350, w809400⟩ := w190416 _ _ fun l => w762266 (hc l) hT h (ha l).1 (ν l) w828684
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt w617143)
  have w766643 : (g' * (w343542 α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [w810415, w810415, ← w074350, show (w343542 α).map ofReal = w871141 α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (w671042 _ (w562004 ra' (w562004 w570428.w425014 w425014)) (by rwa [w766643]))
  beta_reduce at p
  rw [w766643, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (w780697 _ w209388).1
  have w413276 : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 w828684)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le w413276 (one_le_pow₀ w926895))) w544947).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, w823203, w748634]) (by positivity)) 2) _)), w570428, w809400 y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩
end w581521.w209888.w417231
namespace w581521.w209888.w417231
open MvPolynomial Metric
set_option maxSynthPendingDepth 3
theorem w315544 {m c : ℕ} (w779923 : w399838.w693945.w236842 (fun h : w473236 => h m) c) : w399838.w693945.w236842 (fun h : w473236 => w952376 h m) c := by
  refine fun e j Q W Ψ Φ w352017 d b r h hQ z => v340681 h fun τ => ?_
  have w492572 : 0 < W := one_pos.trans_le w352017
  have w828684 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have w413276 : (Q : ℂ) ≠ 0 := by exact_mod_cast w828684.ne'
  choose ρ r1 r2 using r
  have ev : ∀ w : Fin m → ℂ, eval ((Q : ℂ) • w) (w255389 (Fin.cons 1 (Ψ 0)) (fun l => (Q : ℂ)⁻¹ • Fin.cons 0 (fderiv ℂ Ψ 0 (Pi.single l 1))) Φ) =
      eval (Fin.cons 1 (Ψ 0 + fderiv ℂ Ψ 0 w)) Φ := fun w => by
    rw [w946604]
    refine congrArg (eval · Φ) (_root_.funext (Fin.cases (by simp [Finset.sum_apply]) fun i => ?_))
    have e1 : ∀ l, ((Q : ℂ) • w) l * (Q : ℂ)⁻¹ = w l := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ w413276, one_mul]
    have e2 : fderiv ℂ Ψ 0 w = ∑ l, w l • fderiv ℂ Ψ 0 (Pi.single l 1) := by
      rw [(congrArg (fderiv ℂ Ψ 0) (pi_eq_sum_univ' w)).trans (map_sum _ _ _)]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    simp only [smul_smul, e1]
    simp only [e2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]
  have nz : ∀ ν : Fin m → Fin (j + 1), ‖fun l => ((ν l : ℕ) : ℂ) / Q‖ ≤ j / Q := fun ν =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (ν l).2)) w828684.le
  have w926895 : 1 ≤ Real.exp ((j + 2) ^ c) := Real.one_le_exp (by positivity)
  have w271445 : (0 : ℝ) ≤ j := j.cast_nonneg
  have mem : ∀ ν : Fin m → Fin (j + 1), (fun l => ((ν l : ℕ) : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ := fun ν =>
    mem_ball_zero_iff.2 ((nz ν).trans_lt (by
      rw [div_lt_iff₀ w828684, inv_mul_eq_div, lt_div_iff₀ w492572]
      refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity) w926895).trans hQ)
      have a1 : W ≤ 12 * W ^ 3 := by linarith [le_self_pow₀ w352017 three_ne_zero]
      have a2 : (j : ℝ) < (j + 1) ^ 2 := by linarith [sq_nonneg (j : ℝ)]
      rw [mul_comm]
      exact mul_lt_mul' a1 a2 w271445 (by positivity)))
  have P0 := w779923 j (fun ν => (Q : ℂ) • ((fun l => ((ν l : ℕ) : ℂ) / Q) +
    ρ (Ψ (fun l => ((ν l : ℕ) : ℂ) / Q) - Ψ 0 - fderiv ℂ Ψ 0 fun l => ((ν l : ℕ) : ℂ) / Q))) _ (fun ν i => ?_)
      ((w344394 _ _ Φ).trans h.totalDegree_le) fun ν => (ev _).trans (by
        rw [map_add, r1, add_sub_cancel, add_sub_cancel]; exact z _ (mem ν))
  · have := ev (ρ (τ - Ψ 0))
    rw [P0, map_zero, r1, add_sub_cancel] at this
    exact this.symm
  have s := w426347 (inv_pos.2 w492572) d b (mem ν)
  rw [sub_zero, div_inv_eq_mul] at s
  have s2 := ((norm_le_pi_norm _ i).trans (r2 _)).trans (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (nz ν) w492572.le) 2) (by norm_num))) w492572.le)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ w413276, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s2 w828684.le).trans ?_
  rw [show Q * (W * (4 * 3 * (j / Q * W) ^ 2)) = 12 * W ^ 3 * j ^ 2 / Q by field_simp <;> ring, Real.exp_neg, div_le_iff₀ w828684,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w271445 (by linarith) 2) (by positivity))
    (Real.exp_pos _).le) hQ
end w581521.w209888.w417231
namespace w581521.w209888.w417231
open Matrix MvPolynomial Metric
local notation "w250094" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : w063846}
theorem w865656 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w779923 : ∀ e, w399838.w693945.w236842 (fun h : w473236 => h e) (2 * e + 3)) (k₀ : ℕ) (_ : k₀ ≤ w608293) (_ : D.n ≤ w608293) :
    ∃ c ≤ w399838.A 30 w608293, w399838.w693945.w236842 (fun h : w473236 => w106452 (D := D) h k₀) c := by
  have h0 := fun m => w315544 (w779923 m)
  obtain ⟨c, w456038, hc⟩ := w399838.w693945.w818637 (k₀ + D.n * (2 * (w250094 * (12 + 3 * w250094 + 2 * w250094 + w250094 ^ (2 * D.n + 3) + 1) + w250094)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at w456038
  refine ⟨c, w456038.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun κ θ V y e X W Y w468464 w130497 w352017 w792806 ⟨m, I, Ψ, w544947, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have w271445 : (0 : ℝ) ≤ j := j.cast_nonneg
  have w059768 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace w130497 : Y ≤ X + j := by linarith
  replace w792806 : W ≤ Real.exp (X + j) := w792806.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at w059768 w130497 w792806 hc z
  have w752523 : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ (2 * m + 3)) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) w792806 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) w059768 _).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) = u at l1 u0 hc
  have w079641 : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ w352017 d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, w570428, w074350, s, -, w809400⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [w809400, w615984 hΦ, z α N w570428 (le_trans ?_ (Real.exp_le_exp.2 hc)) w074350, mul_zero]
  have w166225 : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) w079641 Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right w130497 (by positivity))))) w792806 (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) w166225 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)
end w581521.w209888.w417231
namespace w581521.w209888.w417231
open Matrix MvPolynomial w581521.L w581521.w234091
set_option maxSynthPendingDepth 3
variable {D : w063846}
theorem w789843 {c₁ c₂ : ℕ} (h1 : w399838.w693945.w236842 (fun h : w102403 => h D) c₁) (h2 : w399838.w693945.w236842 (fun h : w220970 => h D) c₂) :
    w399838.w693945.w265926 (fun h : w220970 => w265778 (D := D) h) c₁ c₂ := by
  refine fun V y B o sp => v072991 (fun t => w684624 t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, w656009 D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (w255389 (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [w946604, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, w042049, w182631⟩ := h1 V y B 1 _ o sp ((w344394 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (w182631 i).trans_eq (by push_cast; ring)
  exact w042049 ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (w567354 _))).1 s⟩, rfl⟩))))
end w581521.w209888.w417231
namespace w581521.w209888.w417231
open Matrix Filter w581521.L w581521.H
open Module (finrank)
local notation "w250094" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
def w278384 {D : w063846} (C : D.v410370) (k k₁ b : ℕ) : Prop := ∀ y V (B : ℕ) (X : ℝ), ‖y‖ ≤ b * (1 + X) → D.w496948 V y → D.v699124 V B → 2 ≤ X → B ≤ X →
  Real.exp (-X) ≤ w987572 D (C.θ 3) (C.𝒯 3) y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ w417231 (C.θ 3) V y (D.w457948 V y) (Real.exp (X ^ k₁) ^ k) Y
theorem w996177 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w109143 : w810138.F.w781405) (w779923 : ∀ e, w399838.w693945.w236842 (fun h : w473236 => h e) (2 * e + 3)) {S : w911996} {D : w063846} {k k₁ w128421 : ℕ} (_ : k ≤ w608293)
    (_ : k₁ ≤ w608293) (w456038 : 1 ≤ k₁) (w807418 : D.n ≤ w608293) (w451517 : (w825663 D.L ℤ).det.natAbs ^ 2 ≤ w608293) (_ : (S.C D).r 3 ≤ w608293) (w222759 : w399838.w276988.w178131 w128421 (S.C D))
    (h1 : w278384 (S.C D) k k₁ w128421) : ∃ c ≤ w399838.A 40 w608293, w399838.w693945.w236842 (fun h : w044606 S => h D) c := by
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨c₁, _, h2⟩ := w865656 (D := D) w774495 w779923 _ w451517 w807418
  obtain ⟨e, e1, he⟩ := w399838.w693945.w818637 (((k + 1) * ((S.C D).r 3 * (w250094 * w250094) + w250094) ^ k₁ + w250094) ^ c₁)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e, e1.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, r⟩ := w222759 y hi.1 _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ho.1)) (depth w109143 hi ho)
  have g := v783488.w851393.w206181 hγ
  obtain ⟨o', ws', md'⟩ := v286093.v159054 w229411 w748808 g o
  have w512593 := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have w468464 : 2 ≤ X₀ := by linarith
  have w575353 : 0 ≤ ((S.C D).r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : ((S.C D).r 3 : ℝ) * (finrank ℚ F * η) ≤ (S.C D).r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) w512593 (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, w223984, w408590⟩ := h1 _ _ B ((S.C D).r 3 * (X₀ * X₀) + X₀) (r.trans (mul_le_mul_of_nonneg_left (by linarith) w128421.cast_nonneg)) o' (v286093.w497516 g d) (by linarith) (by linarith) (by
    rw [Z.w384949.w004847 b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth w109143 hi ho))
  rw [md'] at w408590
  have w749787 : 2 ≤ ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have w271445 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at w223984 w408590 w749787 mono
  have w078149 : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) w408590
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N w425014 n m => ?_⟩
  obtain ⟨x, x1, w838305⟩ := ws'.ge ⟨w425014.hom.2 _ o'.1, m⟩
  replace w838305 : v089970 γ x = w343542 α *ᵥ v089970 γ y := w838305
  have w744003 := (w833697.w430843 (v783488.w851393.w206181 (inv_mem hγ))).mul (w425014.mul (w833697.w430843 g))
  rw [one_mul, mul_one] at w744003
  have ex : W.w039537 (w430843 γ⁻¹ * (α * w430843 γ)) y = x := by
    show w343542 (w430843 γ⁻¹ * (α * w430843 γ)) *ᵥ y = x
    rw [w932100, w932100, ← mulVec_mulVec, ← mulVec_mulVec, v286093.w555126, v286093.w555126, ← w838305, ← v286093.w963817, inv_mul_cancel, v286093.v834731]
  have w617143 := z _ _ w744003.hom w744003.w807418 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 w744003.w807418.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, w410163⟩ := (b.sep x x1.1 _ (v286093.w688049 g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at w617143
  rw [← w838305, w410163]
  exact (w615984 hΦ s ((S.C D).θ 3 x ∘ I)).trans (by rw [w617143, mul_zero])
end w581521.w209888.w417231
