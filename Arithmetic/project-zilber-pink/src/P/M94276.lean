import P.M69043
import P.M77652
import P.M67010
import P.M95035

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix Complex Metric w581521.L w581521.Z.w384949
open w581521.w964983 (w379299)
open w581521.v783488 (w122178)
open w581521.w926680 (w871141)
open w810138.F (v343061)
variable {D : w063846}

def w417231 {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) (V : w508236 D.n) (y : w295602 D.n ℝ) (e : ℕ) (W : ℝ) (Y : ℕ) : Prop :=
  ∃ (m : ℕ) (I : Fin (e + 1) → κ) (Ψ : (Fin m → ℂ) → Fin e → ℂ), m ≤ D.n ∧ DifferentiableOn ℂ Ψ (ball 0 W⁻¹) ∧
    (∀ z ∈ ball (0 : Fin m → ℂ) W⁻¹, ‖Ψ z‖ ≤ 3) ∧ (∀ τ, ∃ c, fderiv ℂ Ψ 0 c = τ ∧ ‖c‖ ≤ W * ‖τ‖) ∧
    ∀ (ν : Fin m → ℕ) (Q : ℕ), 0 < Q → (fun l => (ν l : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ → ∃ (α : w427199 D.n ℚ) (N : ℕ),
      (N : ℝ) ≤ ((Q ^ Y * W) ^ 2) ^ D.n ∧ w833697 D N α ∧ w343542 α *ᵥ y - y ∈ w398963 V ∧
        w810138.w478944 (θ (w343542 α *ᵥ y) ∘ I) (Fin.cons 1 (Ψ fun l => (ν l : ℂ) / Q))

theorem w833697.w425014 {N : ℕ} {α : w427199 D.n ℚ} (h : w833697 D N α) : w379299 D (w343542 α) := by
  have := h.det.isUnit.map (Rat.castHom ℝ)
  rw [RingHom.map_det] at this
  exact ⟨⟨this, w381899 h.hom⟩, h.hom.2⟩
theorem v812463 {n m : ℕ} {V : w508236 n} {a : Fin m → w295602 n ℤ} {E : ℝ} (w926895 : 1 ≤ E) (w544947 : m ≤ n) (b : ∀ l i, |(a l i : ℝ)| ≤ E)
    (li : LinearIndependent ℚ fun l => w684624 (a l)) (sp : V ≤ Submodule.span ℚ (Set.range fun l => w684624 (a l))) {μ : Fin m → ℕ}
    (w310890 : ∀ l, 0 < μ l) {ξ : w295602 n ℂ} (h : ξ ∈ v015092 V) : ∃ w : Fin m → ℂ, (∑ l, (w l * μ l) • fun i => (a l i : ℂ)) = ξ ∧
      ‖w‖ ≤ n * (n.factorial * E ^ n) * ‖ξ‖ := by
  have le : v015092 V ≤ Submodule.span ℂ (Set.range fun l i => (a l i : ℂ)) := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp hx)
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => r l, funext fun i => by simp [v337716, w729349, w684624, Finset.sum_apply]⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (le h)
  refine ⟨fun l => c l / μ l, Finset.sum_congr rfl fun l _ => by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (w310890 l).ne')],
    le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun l => ?_) ((w200507 a w926895 b li c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.2 w544947) (mul_le_mul (Nat.cast_le.2 (Nat.factorial_le w544947)) (pow_le_pow_right₀ w926895 w544947) (by positivity)
        (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)))⟩
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.2 (w310890 l))).trans (norm_le_pi_norm c l)

open Polynomial in
theorem w190154 (c : w122178 D) : ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) V y (E : ℝ) (Y m : ℕ) (a : Fin m → w295602 D.n ℤ),
    2 ≤ E → D.w496948 V y → 1 + ‖y‖ ≤ E → Y + 1 ≤ E → m ≤ D.n →
    (∀ l, w684624 (a l) ∈ V ∧ (∀ i, |(a l i : ℝ)| ≤ E) ∧ ∃ G q μ, w656009 D (a l) Y G q μ) → LinearIndependent ℚ (fun l => w684624 (a l)) →
    V ≤ Submodule.span ℚ (Set.range fun l => w684624 (a l)) → (∀ t, w379299 D t → t *ᵥ D.y₀ = y → ∃ (i₀ : κ) (I : Fin c.N → κ),
      AnalyticOnNhd ℂ (fun v => v343061 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd D.y₀) E⁻¹) ∧
      (∀ v ∈ ball (c.cd D.y₀) E⁻¹, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖v343061 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      E⁻¹ ≤ ‖(fderiv ℂ (fun v => v343061 θ i₀ (t *ᵥ c.pt v) ∘ I) (c.cd D.y₀)).det‖) → w417231 θ V y (D.w457948 V y) (E ^ k) Y := by
  obtain ⟨Φ, T, ε, K, ε0, K0, w976041, w050304, w596585, w671042⟩ := w412024 c
  obtain ⟨S, hS⟩ := w964983.P.v818318 (D := D)
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin D.n × Fin c.N => ‖c.B p.1 p.2‖
  obtain ⟨k, hk⟩ := w240538 (4 * X ^ 2 + 2 * (C (D.n : ℝ) * (C |S| * X) * (C (D.n : ℝ) * (C (D.n : ℝ) * (2 * X ^ 2) + 1) ^ D.n * (C |S| * X))) *
    (4 * X ^ 2) * (C ε⁻¹ + C K * X) + C (D.n : ℝ) * (C (D.n.factorial : ℝ) * X ^ D.n) * (C (D.n : ℝ) * (C |S| * X) * (C (c.N : ℝ) * C |B| *
      (X * (C (c.N : ℝ) * (C (c.N.factorial : ℝ) * (6 * X) ^ c.N) * C (D.n : ℝ))))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun κ _ θ V y E Y m a E2 h w223984 w590009 w544947 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have w926895 : 1 ≤ E := one_le_two.trans E2
  have w465394 : 0 < E := one_pos.trans_le w926895
  have w492572 : 0 < E ^ k := pow_pos w465394 k
  generalize E ^ k = W at hk w492572 ⊢
  obtain ⟨g, g', w425014, ra', e, hg⟩ := w568519 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ |S| * E ∧ ‖g'.map ofReal i j‖ ≤ |S| * E := fun i j => by
    have s := hS g w425014.1 i j
    have t := mul_le_mul (le_abs_self S) w223984 (by positivity) (abs_nonneg S)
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
  generalize D.n * (|S| * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * (|S| * E)) = R at w279730 hk w669257
  obtain ⟨i₀, I₀, u1, w780697, w991243⟩ := hu g w425014 hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => v343061 θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 w991243
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v w573381 => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (v343061 θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (w780697 v w573381).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * ε⁻¹ := by positivity
  have w823203 : 0 ≤ K * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, w513829⟩ : ∃ J : ℝ, J = D.n * (|S| * E) * (c.N * |B| * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have w847787 : 0 ≤ J := by rw [w513829]; positivity
  have w748634 : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * ε⁻¹ + K * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [w513829]; ring) hk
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
    have w583709 := w388355 (abs_nonneg B) (fun i j => (hB (i, j)).trans (le_abs_self B)) (T (g'.map ofReal *ᵥ ξ))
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
