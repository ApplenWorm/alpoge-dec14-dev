import P.M23627
import P.M82549

set_option autoImplicit false
noncomputable section
namespace w581521.G
open Matrix Filter Topology w581521.v783488 w810138.w468798 w228282.w468798
open MvPolynomial (eval rename)
open w581521.w964983 (v930430)

namespace w905513
theorem w487805 {n : ℕ} {P A : w427199 n ℂ} (hP : P * P = P) (u : IsUnit A.det) (h : (1 - P) * A * P = 0) :
    (1 - P) * A⁻¹ * P = 0 := by
  have st : ∀ B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)),
      LinearMap.mulLeft ℂ A B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)) := fun B (e : (1 - P) * B * P = 0) => by
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    show (1 - P) * (A * B) * P = 0
    rw [← mul_assoc, mul_assoc _ B, e, ← mul_assoc, h, zero_mul]
  obtain ⟨B, e⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft ℂ A).restrict st) (fun B B' e =>
    Subtype.ext (((isUnit_iff_isUnit_det A).2 u).mul_left_cancel (congrArg Subtype.val e)))
    ⟨1, show (1 - P) * 1 * P = 0 by rw [mul_one, sub_mul, one_mul, hP, sub_self]⟩
  rw [inv_eq_right_inv (show A * B.1 = 1 from congrArg Subtype.val e)]
  exact B.2

theorem v347674 {D : w063846} (ch : N.w722121) (aut : N.w781405) {y : w295602 D.n ℝ} (hy : y ∈ D.X) {G : w427199 D.n ℂ} (u : IsUnit G.det)
    (h : (1 - D.v132842 y) * G * D.v132842 D.y₀ = 0) :
    D.v132842 D.y₀ * G⁻¹ * D.v132842 y = G⁻¹ * D.v132842 y ∧ D.v132842 y * G⁻¹⁻¹ * D.v132842 D.y₀ = G⁻¹⁻¹ * D.v132842 D.y₀ := by
  have a := w178691 ch aut hy
  have b := ((aut D).1 _ (((aut D).2.2 _ w851393.w347119).2.1 (-D.co D.y₀ y) (by
    rw [mulVec_neg, (((ch D).1 _ w851393.w347119).2 y hy).1]))).1
  generalize D.e2 (-D.co D.y₀ y) = E at a b
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  refine ⟨?_, by rw [nonsing_inv_nonsing_inv _ u, ← h]⟩
  have c := w487805 (A := E * G) (w851393.w078241 D.mem) (det_mul E G ▸ b.mul u) (by
    rw [← mul_assoc, mul_assoc _ G, h, ← mul_assoc, ← mul_assoc, a, zero_mul, zero_mul])
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at a
  have d := congrArg (· * (E * D.v132842 y)) c
  simp only [zero_mul] at d
  rw [mul_assoc, ← a, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ b, sub_mul, one_mul,
    sub_eq_zero, ← mul_assoc] at d
  exact d.symm

theorem v451631 {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {c₀ : κ} {y : A} (n : θ y c₀ ≠ 0) {Q : MvPolynomial κ ℂ} {w : ℕ}
    (q : Q.IsHomogeneous w) : eval (θ y) Q = θ y c₀ ^ w * eval (w810138.F.v343061 θ c₀ y) Q := by
  rw [← w228282.w468798.w145791 q]
  exact congrArg (eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)

theorem w362200 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : w810138.F.v827334 X θ 𝒯) {c₀ : κ}
    {T : Finset κ} (hT : T ∈ 𝒯) {h : MvPolynomial κ ℂ} {w : ℕ} (q : h.IsHomogeneous w)
    (h0 : ∀ x, eval x h ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) (z : Option κ → ℂ)
    (hz : ∀ f, (∀ y ∈ X, eval (θ y) h ≠ 0 → eval (w902835 θ c₀ h y) f = 0) → eval z f = 0) :
    ∃ y ∈ X, eval (θ y) h ≠ 0 ∧ w902835 θ c₀ h y = z := by
  have r : ∀ y P, eval (w902835 θ c₀ h y) (rename some P) = eval (w810138.F.v343061 θ c₀ y) P := fun y P => MvPolynomial.eval_rename _ _ _
  have a1 := hz (.X (some c₀) - 1) fun y _ n => by
    rw [map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero]
    exact div_self (h0 _ n).1
  have a2 := hz (rename some h * .X none - 1) fun y _ n => by
    rw [map_sub, map_one, map_mul, MvPolynomial.eval_X, r, sub_eq_zero]
    exact mul_inv_cancel₀ (right_ne_zero_of_mul (v451631 (h0 _ n).1 q ▸ n))
  rw [map_sub, map_one, sub_eq_zero] at a1 a2
  rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X] at a2
  rw [MvPolynomial.eval_X] at a1
  have a3 := left_ne_zero_of_mul_eq_one a2
  obtain ⟨y, hy, s, -, e⟩ := m.image (z ∘ some) (fun e => (h0 _ a3).1 (congrFun e c₀)) ⟨T, hT, (h0 _ a3).2⟩
    fun k P p v => (MvPolynomial.eval_rename _ _ _).symm.trans (hz _ fun y hy n => (r y P).trans
      ((mul_eq_zero.1 ((v451631 (h0 _ n).1 p).symm.trans (v y hy))).resolve_left (pow_ne_zero _ (h0 _ n).1)))
  have w560602 : w810138.F.v343061 θ c₀ y = z ∘ some := funext fun k => by
    rw [e, eq_inv_of_mul_eq_one_left ((congrFun e c₀).symm.trans a1)]
    exact div_eq_inv_mul _ _
  refine ⟨y, hy, right_ne_zero_of_mul (w228282.w468798.w145791 q s (θ y) ▸ e ▸ a3), funext ?_⟩
  rintro (_ | k)
  · exact (congrArg (fun x => (eval x h)⁻¹) w560602).trans (eq_inv_of_mul_eq_one_right a2).symm
  · exact congrFun w560602 k
end w905513

open w905513 in
theorem w656176 (ch : N.w722121) (aut : N.w781405) (w135551 : w964983.w658972) (w457948 : v824674) (w325679 : w580855) : w366161 := by
  intro D M κ _ θ 𝒯 hM h3 hB c y₁ hy₁
  classical
  obtain ⟨𝓗, hH, w107538, -, w499379⟩ := w457948 D c
  have w043532 := fun v w573381 => (c.bij.1 v w573381).1
  obtain ⟨a, w986238⟩ : ∃ a : D.w499190 M → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ γ, a γ = fun v => c.cd (v089970 γ.1 (c.pt v)) :=
    ⟨_, fun _ => rfl⟩
  have pa : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ c.pt (a γ v) = v089970 γ.1 (c.pt v) ∧ DifferentiableAt ℂ (a γ) v := fun γ v w573381 => by
    have := c.bij.2 _ (w851393.w893910 (w851393.w206181 γ.2) (w043532 v w573381))
    rw [w986238]
    exact ⟨this.1, this.2.1, (c.w499379 _ (w851393.w206181 γ.2) v w573381).differentiableAt⟩
  have w464246 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((w499379 _).1 ((hH F).1 h).1).congr c.op.1 fun v w573381 => congrArg F (c.bij.1 v w573381).2
  have up : ∀ φ ∈ D.w414667, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (w887782 h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have w885046 : ∀ k, (fun v => θ (c.pt v) k) ∈ 𝓗 := fun k => up _ (hB.w499379 k)
  obtain ⟨v1, hv1, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y₁ := ⟨_, (c.bij.2 _ hy₁).1, (c.bij.2 _ hy₁).2.1⟩
  obtain ⟨c₀, t0⟩ := Function.ne_iff.1 (hB.model.ne _ hy₁)
  obtain ⟨T, hT, t1⟩ := hB.model.w344779 _ hy₁
  obtain ⟨f, inj⟩ := w667821 hB (fun k => w464246 _ (w885046 k)) hv1 t0
  obtain ⟨k₀, w450000, full⟩ := hB.full
  have f1 : ∀ {w φ}, D.w387038 M w φ → ∀ γ, ∀ v ∈ c.Ω, φ (c.pt (a γ v)) = D.w825404 (v930430 D γ.1) (c.pt v) ^ w * φ (c.pt v) :=
    fun h γ v w573381 => by rw [(pa γ v w573381).2.1]; exact h.2 _ γ.2 _ (w043532 v w573381)
  have f2 : ∀ w, ∀ F ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, F (a γ v) = (D.w825404 (v930430 D γ.1) (c.pt v) ^ k₀) ^ w * F v) →
      ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous w ∧ ∀ v ∈ c.Ω, F v = eval (θ (c.pt v)) Q := fun w F x x' => by
    obtain ⟨Q, w087246, w105579⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x, fun γ hγ y hy => by
      have := x' ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      simp only [w986238, (c.bij.2 y hy).2.1, ← pow_mul] at this
      exact this⟩
    exact ⟨Q, w087246, fun v w573381 => (congrArg F (c.bij.1 v w573381).2).symm.trans (w105579 _ (w043532 v w573381))⟩
  have w089370 : ∀ k, D.w387038 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have w896870 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.w825404 (v930430 D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => f1 (w089370 k)
  have w271445 : ∀ γ : D.w499190 M, ∀ v ∈ c.Ω, D.w825404 (v930430 D γ.1) (c.pt v) ^ k₀ ≠ 0 := fun γ v w573381 z =>
    hB.model.ne _ (w043532 _ (pa γ v w573381).1) (funext fun k => (w896870 k γ v w573381).trans (by rw [z, zero_mul]; rfl))
  obtain ⟨j, w517287, g1, g2, w731638⟩ := ((tendsto_id.const_mul_atTop' w450000).eventually (w135551 D M hM h3 _ hy₁)).exists
  have w969539 : ∀ γ, ∀ v ∈ c.Ω, w517287 (c.pt (a γ v)) = (D.w825404 (v930430 D γ.1) (c.pt v) ^ k₀) ^ j • (v930430 D γ.1 * w517287 (c.pt v)) :=
    fun γ v w573381 => by rw [(pa γ v w573381).2.1, ← pow_mul]; exact (w731638 _ (w043532 v w573381)).2 _ γ.2
  have mG : w087111 𝓗 fun v => w517287 (c.pt v) := fun i l => up _ (g1 i l)
  have w084346 : ∀ γ : D.w499190 M, (v930430 D γ.1).det ^ 2 = 1 := fun γ => by
    rw [v930430, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  obtain ⟨x, hx⟩ : ∃ x : κ → (Fin c.N → ℂ) → ℂ, ∀ k v, x k v = θ (c.pt v) k * (θ (c.pt v) c₀)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have w804753 : ∀ v k, w810138.F.v343061 θ c₀ (c.pt v) k = x k v := fun v k => (div_eq_mul_inv _ _).trans (hx k v).symm
  have w596062 : ∀ γ, ∀ v ∈ c.Ω, w810138.F.v343061 θ c₀ (c.pt (a γ v)) = w810138.F.v343061 θ c₀ (c.pt v) := fun γ v w573381 => funext fun k => by
    rw [w810138.F.v343061, w896870 _ γ v w573381, w896870 _ γ v w573381, mul_div_mul_left _ _ (w271445 γ v w573381)]; rfl
  obtain ⟨J, w513829⟩ : ∃ J : (Fin c.N → ℂ) → Matrix (Fin c.N) (Fin c.N) ℂ, ∀ v k p,
    J v k p = fderiv ℂ (x (f k)) v (Pi.single p 1) := ⟨fun v => of _, fun _ _ _ => rfl⟩
  have w665339 : ∀ (φ : (Fin c.N → ℂ) → ℂ) v w, fderiv ℂ φ v w = ∑ p, fderiv ℂ φ v (Pi.single p 1) * w p := fun φ v w => by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have w500984 : ∀ v w k, fderiv ℂ (x (f k)) v w = (J v *ᵥ w) k := fun v w k =>
    (w665339 _ v w).trans (Finset.sum_congr rfl fun p _ => by rw [← w513829])
  have w273546 : ∀ k, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → AnalyticAt ℂ (x k) v := fun k v w573381 n => by
    rw [funext (hx k)]
    exact (w464246 _ (w885046 _) v w573381).mul ((w464246 _ (w885046 _) v w573381).inv n)
  obtain ⟨w850611, w487940, w271016, w784294⟩ : ∃ w850611 ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, w850611 (a γ v) = D.w825404 (v930430 D γ.1) (c.pt v) ^ ((c.N + 1) * k₀ + 1) * w850611 v) ∧
      ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → w850611 v = θ (c.pt v) c₀ ^ (c.N + 1) * (J v).det := by
    have := w325679 D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => w089370 _
    refine ⟨_, up _ this.1, f1 this, fun v w573381 n => ?_⟩
    beta_reduce
    rw [(c.bij.1 v w573381).2]
    refine w307282 _ (fun k => x (f k) v) _ _ rfl fun k => congrArg₂ (Fin.cons (α := fun _ => ℂ)) (by rw [hx, inv_mul_cancel_right₀ n]; rfl)
      (funext fun p => ?_)
    have a0 := w464246 _ (w885046 c₀) v w573381
    have : (fun y => θ (c.pt y) (f k)) =ᶠ[𝓝 v] (fun y => θ (c.pt y) c₀) * x (f k) :=
      (a0.continuousAt.eventually_ne n).mono fun y hy => by rw [Pi.mul_apply, hx, mul_comm, inv_mul_cancel_right₀ hy]
    rw [w513829]
    exact (congrArg (· (Pi.single p 1)) (this.fderiv_eq.trans (fderiv_mul a0.differentiableAt
      (w273546 _ v w573381 n).differentiableAt)) :)
  obtain ⟨P, p1, p2⟩ := f2 (j * D.n * 2 + ((c.N + 1) * k₀ + 1)) _ (mul_mem (pow_mem mG.det 2) (pow_mem w487940 k₀))
    fun γ v w573381 => by
      simp only [Pi.mul_apply, Pi.pow_apply, w969539 γ v w573381, det_smul, det_mul, Fintype.card_fin, mul_pow, w084346, w271016 γ v w573381]
      ring
  obtain ⟨w, hp, hw, h0, w005041, w766643⟩ : ∃ (w : ℕ) (hp : MvPolynomial κ ℂ), hp.IsHomogeneous w ∧
      (∀ x, eval x hp ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) ∧ (fun v => eval (θ (c.pt v)) hp) ∈ 𝓗 ∧ ∀ v ∈ c.Ω,
        eval (θ (c.pt v)) hp = (w517287 (c.pt v)).det ^ 2 * w850611 v ^ k₀ * (θ (c.pt v) c₀ * ∏ i ∈ T, θ (c.pt v) i) := by
    have q := p1.mul ((MvPolynomial.isHomogeneous_X ℂ c₀).mul (MvPolynomial.IsHomogeneous.prod T (fun i => .X i)
      (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i))
    refine ⟨_, _, q, fun x n => ?_, up _ ((full _ _).2 ⟨_, q, fun _ _ => rfl⟩).1, fun v w573381 => ?_⟩
    · simp only [map_mul, map_prod, MvPolynomial.eval_X] at n
      exact mul_ne_zero_iff.1 (right_ne_zero_of_mul n)
    · simp only [map_mul, map_prod, MvPolynomial.eval_X, ← p2 v w573381, Pi.mul_apply, Pi.pow_apply]
  clear p1 p2 w271016 w089370 f1 full
  have w168457 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt (a γ v))) hp = (D.w825404 (v930430 D γ.1) (c.pt v) ^ k₀) ^ w * eval (θ (c.pt v)) hp :=
    fun γ v w573381 => by
      rw [← w228282.w468798.w145791 hw]
      exact congrArg (eval · hp) (funext fun k => w896870 k γ v w573381)
  have w902915 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → eval (θ (c.pt (a γ v))) hp ≠ 0 := fun γ v w573381 n =>
    w168457 γ v w573381 ▸ mul_ne_zero (pow_ne_zero _ (w271445 γ v w573381)) n
  obtain ⟨𝓠, le, w087246, w105579⟩ := w348245 c.op.1 w464246 w107538 w005041
  have poly : ∀ φ ∈ 𝓠, (∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → φ (a γ v) = φ v) → ∃ A, ∀ v ∈ c.Ω,
      eval (θ (c.pt v)) hp ≠ 0 → φ v = eval (w902835 θ c₀ hp (c.pt v)) A := fun φ m i => by
    obtain ⟨e, F, mF, w772004⟩ := (w087246 _ m).2.2
    obtain ⟨Q, r1, r2⟩ := f2 (w * (e + 1)) _ (mul_mem mF w005041) fun γ v w573381 => by
      rw [Pi.mul_apply, Pi.mul_apply]
      by_cases n : eval (θ (c.pt v)) hp = 0
      · simp [w168457 γ v w573381, n]
      · rw [← w772004 v w573381 n, ← w772004 _ (pa γ v w573381).1 (w902915 γ v w573381 n), i γ v w573381 n, w168457 γ v w573381, pow_mul _ w]
        ring
    refine ⟨rename some Q * .X none ^ (e + 1), fun v w573381 n => ?_⟩
    have n0 := (h0 _ n).1
    have w080042 := r2 v w573381
    rw [Pi.mul_apply, ← w772004 v w573381 n, v451631 n0 r1, mul_assoc, ← pow_succ, v451631 n0 hw, mul_pow, pow_mul, mul_left_comm] at w080042
    rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    show _ = eval (w810138.F.v343061 θ c₀ (c.pt v)) Q * (eval (w810138.F.v343061 θ c₀ (c.pt v)) hp)⁻¹ ^ (e + 1)
    rw [← mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ n0)) w080042, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ (right_ne_zero_of_mul (v451631 n0 hw ▸ n)))]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w450000.ne'
  have n1 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → (w517287 (c.pt v)).det ≠ 0 ∧ IsUnit (J v).det := fun v w573381 n => by
    have := mul_ne_zero_iff.1 (left_ne_zero_of_mul (w766643 v w573381 ▸ n))
    exact ⟨fun e => this.1 (by rw [e, sq, zero_mul]), Ne.isUnit fun e => this.2 (by
      rw [w784294 v w573381 (h0 _ n).1, e, mul_zero, pow_succ, mul_zero])⟩
  have m0 := le (w885046 c₀)
  have m1 := le mG.det
  have w066881 := le w487940
  have w377402 := le (prod_mem (t := T) fun i _ => w885046 i)
  have w894543 := w105579 (fun v => θ (c.pt v) c₀) _ (mul_mem (mul_mem (pow_mem m1 2) (pow_mem w066881 (k' + 1))) w377402) fun v w573381 _ => by
    simp only [w766643 v w573381, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]; ring
  obtain ⟨G, hG⟩ : ∃ G : (Fin c.N → ℂ) → w427199 D.n ℂ, G = fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • w517287 (c.pt v) := ⟨_, rfl⟩
  have w258653 : w087111 𝓠 G := by
    simp only [hG, ← inv_pow]
    exact w087111.smul (pow_mem w894543 j) fun i l => le (mG i l)
  have w327731 : ∀ v, eval (θ (c.pt v)) hp ≠ 0 → (G v).det * (θ (c.pt v) c₀ ^ j) ^ D.n = (w517287 (c.pt v)).det := fun v n => by
    rw [hG, det_smul, Fintype.card_fin, inv_pow, mul_comm, mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ (h0 _ n).1))]
  have w074350 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → IsUnit (G v).det := fun v w573381 n =>
    (left_ne_zero_of_mul (w327731 v n ▸ (n1 v w573381 n).1)).isUnit
  have w743280 := v365699 w258653 (w105579 _ _ (mul_mem (pow_mem (pow_mem m0 j) D.n) (mul_mem (mul_mem m1 (pow_mem w066881 (k' + 1)))
    (mul_mem m0 w377402))) fun v w573381 n => by
      simp only [w766643 v w573381, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, ← mul_assoc, w327731 v n]; ring)
  have w382937 : ∀ k, x k ∈ 𝓠 := fun k => funext (hx k) ▸ mul_mem (le (w885046 k)) w894543
  have w399601 : w087111 𝓠 J := fun k p => by
    simp only [w513829]
    exact (w087246 _ (w382937 _)).2.1 _
  have w605206 := v365699 w399601 (w105579 _ _ (mul_mem (pow_mem m0 (c.N + 1)) (mul_mem (mul_mem (pow_mem m1 2) (pow_mem w066881 k'))
    (mul_mem m0 w377402))) fun v w573381 n => by
      simp only [w766643 v w573381, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
      rw [← mul_assoc, mul_comm (det _), ← w784294 v w573381 (h0 _ n).1]; ring)
  obtain ⟨X, hX⟩ : ∃ X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ k v, X k v = (J v)⁻¹ *ᵥ Pi.single k 1 :=
    ⟨_, fun _ _ => rfl⟩
  have w125775 : ∀ k p, (fun v => X k v p) ∈ 𝓠 := fun k p => by
    simp only [hX, mulVec_single_one]
    exact w605206 p k
  have w457948 : ∀ k, ∀ φ ∈ 𝓠, (fun v => fderiv ℂ φ v (X k v)) ∈ 𝓠 := fun k φ m => by
    rw [funext fun v => w665339 φ v (X k v)]
    exact w971496 _ fun p => mul_mem ((w087246 _ m).2.1 _) (w125775 k p)
  have w758666 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ φ ∈ 𝓠, ∀ ψ, (∀ y ∈ c.Ω, φ (a γ y) = ψ y) → ∀ z,
      fderiv ℂ φ (a γ v) (fderiv ℂ (a γ) v z) = fderiv ℂ ψ v z := fun γ v w573381 n φ m ψ e z => by
    have : φ ∘ a γ =ᶠ[𝓝 v] ψ := mem_of_superset (c.op.1.mem_nhds w573381) e
    rw [← this.fderiv_eq, fderiv_comp v ((w087246 _ m).1 _ (pa γ v w573381).1 (w902915 γ v w573381 n)).differentiableAt (pa γ v w573381).2.2]
    rfl
  have iX : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ k, X k (a γ v) = fderiv ℂ (a γ) v (X k v) := fun γ v w573381 n k => by
    have e : J (a γ v) *ᵥ fderiv ℂ (a γ) v (X k v) = J v *ᵥ X k v := funext fun l => by
      rw [← w500984, ← w500984]
      exact w758666 γ v w573381 n _ (w382937 _) _ (fun y hy => by rw [← w804753, ← w804753, w596062 γ y hy]) _
    conv_rhs at e => rw [hX, mulVec_mulVec, mul_nonsing_inv _ (n1 v w573381 n).2, one_mulVec]
    rw [hX, ← e, mulVec_mulVec, nonsing_inv_mul _ (n1 _ (pa γ v w573381).1 (w902915 γ v w573381 n)).2, one_mulVec]
  have w097175 : ∀ o, (fun v => w902835 θ c₀ hp (c.pt v) o) ∈ 𝓠 := by
    rintro (_ | k)
    · exact w105579 (fun v => eval (w810138.F.v343061 θ c₀ (c.pt v)) hp) _ (pow_mem m0 w) fun v _ n =>
        (mul_comm _ _).trans (v451631 (h0 _ n).1 hw).symm
    · exact (funext fun v => w804753 v k : (fun v => w902835 θ c₀ hp (c.pt v) (some k)) = x k) ▸ w382937 k
  choose A hA using fun k o => poly _ (w457948 k _ (w097175 o)) fun γ v w573381 n => by
    beta_reduce
    rw [iX γ v w573381 n]
    exact w758666 γ v w573381 n _ (w097175 o) _ (fun y hy => by simp only [w902835, w596062 γ y hy]) _
  have w734432 : ∀ k, w087111 𝓠 fun v => w069117 ℂ (fun v => (G v)⁻¹) v (X k v) * G v := fun k =>
    w087111.mul (f := fun v => w069117 ℂ (fun v => (G v)⁻¹) v (X k v)) (fun p q => w457948 k _ (w743280 p q)) w258653
  choose B hB' using fun k p q => poly _ (w734432 k p q) fun γ v w573381 n => by
    have e1 : ∀ y ∈ c.Ω, G (a γ y) = v930430 D γ.1 * G y := fun y hy => by
      simp only [hG, w969539 γ y hy, w896870 c₀ γ y hy, mul_pow, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero j (w271445 γ y hy))]
    have e2 : w069117 ℂ (fun v => (G v)⁻¹) (a γ v) (X k (a γ v)) = w069117 ℂ (fun v => (G v)⁻¹) v (X k v) * (v930430 D γ.1)⁻¹ :=
      Matrix.ext fun r s => by
        rw [iX γ v w573381 n]
        exact (w758666 γ v w573381 n _ (w743280 r s) (fun y => ((G y)⁻¹ * (v930430 D γ.1)⁻¹) r s) (fun y hy => by
          beta_reduce
          rw [e1 y hy, Matrix.mul_inv_rev]) _).trans (w810138.w468798.w232046 (entryLinearMap ℂ ℂ r s ∘ₗ
            LinearMap.mulRight ℂ (v930430 D γ.1)⁻¹) (fun i l => ((w087246 _ (w743280 i l)).1 v w573381 n).differentiableAt) _)
    beta_reduce
    rw [e1 v w573381, e2, mul_assoc, nonsing_inv_mul_cancel_left _ _ (IsUnit.of_pow_eq_one (w084346 γ) two_ne_zero)]
  refine ⟨c₀, w, hp, fun v => (G v)⁻¹, X, A, fun k => of (B k), hw, ?_, fun i => w464246 _ (w885046 i), w362200 hB.model hT hw h0,
    fun v w573381 n => ?_⟩
  · have e : ⇑(fderiv ℂ (fun y p => w810138.F.v343061 θ c₀ (c.pt y) (f p)) v1) = (J v1).mulVec := funext fun z => by
      simp only [w804753]
      rw [fderiv_pi fun p => (w273546 _ v1 hv1 t0).differentiableAt]
      exact funext fun k => w500984 v1 z k
    rw [e, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det] at inj
    rw [w766643 v1 hv1, w784294 v1 hv1 t0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ t0) inj.ne_zero)))
      (mul_ne_zero t0 t1)
  obtain ⟨w747348, w583709⟩ := v347674 ch aut (w043532 v w573381) (w074350 v w573381 n) (by
    rw [hG, mul_smul_comm, smul_mul_assoc, (w731638 _ (w043532 v w573381)).1, smul_zero])
  refine ⟨(h0 _ n).1, (isUnit_nonsing_inv_det _ (w074350 v w573381 n)).ne_zero, fun p q => (w087246 _ (w743280 p q)).1 v w573381 n, w747348, w583709,
    fun z => ⟨J v *ᵥ z, ?_⟩, fun k => ⟨analyticAt_pi_iff.2 fun p => (w087246 _ (w125775 k p)).1 v w573381 n, fun o => hA k o v w573381 n,
      fun p q => ?_⟩⟩
  · simp only [hX, ← mulVec_smul, ← mulVec_sum]
    rw [← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (n1 v w573381 n).2, one_mulVec]
  · rw [show (of (B k)).map (eval (w902835 θ c₀ hp (c.pt v))) = w069117 ℂ (fun v => (G v)⁻¹) v (X k v) * G v from
      Matrix.ext fun p q => (hB' k p q v w573381 n).symm, mul_nonsing_inv_cancel_right _ _ (w074350 v w573381 n)]
    rfl

end w581521.G
