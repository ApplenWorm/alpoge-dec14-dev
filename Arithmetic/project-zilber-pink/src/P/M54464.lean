import Mathlib
import P.M15531
import P.M82619

set_option autoImplicit false

namespace w299695.w933413

open w160848.K w160848.K.w273655 w160848.K.w766571 w160848.K.w801682 Set Module Function
open w920401 (w523590 W pull w943200)

noncomputable def v749107 (t : Bool) : ℂ →L[ℝ] ℝ := cond t Complex.imCLM Complex.reCLM

theorem w246620 (t : Bool) (z : ℂ) : ‖v749107 t z‖ ≤ ‖z‖ := by
  cases t; exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

variable {n : ℕ} {r : Type}

noncomputable def θ : (Fin n → Matrix r r ℂ) ≃ₗ[ℝ] (Fin n × r × r × Bool → ℝ) where
  toFun A q := v749107 q.2.2.2 (A q.1 q.2.1 q.2.2.1)
  map_add' A B := funext fun q => map_add (v749107 q.2.2.2) _ _
  map_smul' c A := funext fun q => map_smul (v749107 q.2.2.2) c _
  invFun v i := Matrix.of fun a a' => ⟨v (i, a, a', false), v (i, a, a', true)⟩
  left_inv _ := rfl
  right_inv v := funext fun ⟨_, _, _, t⟩ => by cases t <;> rfl

variable [Fintype r]

theorem w114276 {A : Fin n → Matrix r r ℂ} {t : ℝ} (h0 : 0 ≤ t) (h : ∀ i a a', ‖A i a a'‖ ≤ t) : ‖θ A‖ ≤ t :=
  (pi_norm_le_iff_of_nonneg h0).2 fun _ => (w246620 _ _).trans (h _ _ _)

theorem w981994 {y : ℝ} (hy : 4 * Fintype.card r ≤ y) :
    ∃ m : (Fin n × r × r × Bool → ℝ) →L[ℝ] (Fin n × r × r × Bool → ℝ) →L[ℝ] Fin n × r × r × Bool → ℝ,
      (∀ A B, m (θ A) (θ B) = θ (A * B)) ∧ ∀ u v, ‖m u v‖ ≤ y * ‖u‖ * ‖v‖ := by
  have s : ∀ (u : Fin n × r × r × Bool → ℝ) i a a', ‖θ.symm u i a a'‖ ≤ 2 * ‖u‖ := fun u i a a' =>
    (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (norm_le_pi_norm u _) (norm_le_pi_norm u _)).trans (two_mul _).ge)
  have b : ∀ u v : Fin n × r × r × Bool → ℝ, ‖θ (θ.symm u * θ.symm v)‖ ≤ y * ‖u‖ * ‖v‖ := fun u v =>
    le_trans (w114276 (t := 4 * Fintype.card r * ‖u‖ * ‖v‖) (by positivity) fun i a a' => by
      rw [Pi.mul_apply, Matrix.mul_apply]
      refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (s u i a k) (s v i k a')).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring) (by gcongr)
  exact ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v => θ (θ.symm u * θ.symm v))
    (fun _ _ _ => by rw [map_add, add_mul, map_add]) (fun _ _ _ => by rw [map_smul, smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [map_add, mul_add, map_add]) fun _ _ _ => by rw [map_smul, mul_smul_comm, map_smul]) y b,
    fun _ _ => rfl, b⟩

theorem w354946 : w013658 := by
  intro I _ _ L L' c b r μ _ _ _ G G' Ω ψ hb hc h hL hr hμ w601798 w513823 w327731 bG w881250 w236842 hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := w182631 (hb.trans h1)
  have w641148 : w160848.w524132 (2 ^ S) := Nat.pow_le_pow_right (n := 2) two_pos (hb.trans h1)
  have e1 : w160848.w731930 (c + 4) S = w160848.w731930 (c + 2 + 1) (2 ^ S) := (w160848.w506559 (c + 3) 1 S).symm
  generalize 2 ^ S = y at a w641148 e1
  have s : S * (S * (S * 2)) + S * S + 4 * S ≤ y := by
    nlinarith [show S ^ 4 = S * (S * (S * S)) by ring, Nat.mul_le_mul_right (S * (S * S)) (hb.trans h1),
      Nat.mul_le_mul_right (S * S) (hb.trans h1), Nat.mul_le_mul_right S (hb.trans h1)]
  have w739879 : (b : ℝ) ≤ y := Nat.cast_le.2 (by omega)
  have w041028 := fun f hf => (hL f hf).1
  obtain ⟨m, m1, w066881⟩ := w981994 (n := n) (r := r) (y := y) (by exact_mod_cast (by omega))
  obtain ⟨F, f1, -, w207706⟩ := w856974 hE w041028 (fun p => w601798 p.1 p.2) e (fun x => θ fun i => G (x ∘ fun j => e (i, j)))
    (fun i p => ⟨Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.proj (i, p.1, p.2, false)).prod
      (.proj (i, p.1, p.2, true))), fun _ => rfl⟩) hH hP
  have cG : ∀ i a a', ContDiff ℝ 1 fun x : κ → ℝ => G (x ∘ fun j => e (i, j)) a a' := fun i a a' =>
    (w601798 a a' 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  have cc : ContDiff ℝ 1 fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j)) :=
    contDiff_pi.2 fun q => (v749107 q.2.2.2).contDiff.comp (cG _ _ _)
  have w685942 : ∀ x ζ : κ → ℝ, fderiv ℝ (fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j))) x ζ = θ fun i => Matrix.of
      fun a a' => fderiv ℝ (fun y => G y a a') (x ∘ fun j => e (i, j)) (ζ ∘ fun j => e (i, j)) := fun x ζ => funext fun q => by
    rw [w230656 (cc.differentiable one_ne_zero x), HasFDerivAt.fderiv
      (f := fun x : κ → ℝ => θ (fun i => G (x ∘ fun j => e (i, j))) q) ((v749107 q.2.2.2).hasFDerivAt.comp x
        ((cG q.1 q.2.1 q.2.2.1).differentiable one_ne_zero x).hasFDerivAt)]
    exact congrArg (v749107 q.2.2.2) (w252626 (w601798 _ _ 1) _ x ζ)
  have u1 : ∀ u, ∃ A, u = θ (n := n) (r := r) A := fun u => ⟨_, (θ.apply_symm_apply u).symm⟩
  refine (w263977 (y := y) (b := fun M => w920401.w731930 c (max M S)) (fun _ _ u => w301140 le_rfl (max_le_max_right S u))
    ((w610181.1 _ _ b _).1 y (by omega) (w592148 (w419430 e hL) (by omega))) (w210433 h w041028 e h1 h3) (by omega) (by simp)
    (by omega) ?_ ?_ m (θ 1) (fun u v w => ?_) (fun u => ?_) (fun u => ?_) (w114276 zero_le_one fun i a a' => ?_) w066881 _
    (fun x => θ fun i => G' (x ∘ fun j => e (i, j)))
    (fun x ζ => θ fun i => ∑ j, ζ (e (i, j)) • Ω j (x ∘ fun j => e (i, j)))
    (fun (o : Option (Fin n × μ)) x => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) cc.contDiffOn
    (fun ζ => w288885 fun q => ?_) ?_ (fun x _ => ⟨?_, ?_, w114276 y.cast_nonneg fun i a a' => ((bG _).2 a a').1.trans w739879,
      w114276 y.cast_nonneg fun i a a' => ((bG _).2 a a').2.trans w739879, ?_, fun ζ => ?_, fun ζ => ?_⟩) F
    (w251131 f1 (by omega)) ⟨P, le_rfl, w207706⟩).trans ?_
  · have := Nat.mul_le_mul h3 (Nat.mul_le_mul (hr.trans h1) (Nat.mul_le_mul_right 2 (hr.trans h1)))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · have := Nat.mul_le_mul h3 (hμ.trans h1)
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    omega
  · obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩, C, rfl⟩ := And.intro (u1 u) (And.intro (u1 v) (u1 w))
    rw [m1, m1, m1, m1, mul_assoc]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, mul_one]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, one_mul]
  · rw [Pi.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · refine .congr (fun x _ => ?_) (w132791 Finset.univ fun j => w938940
      ((w927881 e q.1 (w513823 j q.2.1 q.2.2.1) (v749107 q.2.2.2)).mono (by omega)) (ζ (e (q.1, j))))
    exact ((congrArg (v749107 q.2.2.2) (Matrix.sum_apply _ _ _ _)).trans (map_sum _ _ _)).trans
      (Finset.sum_congr rfl fun j _ => map_smul (v749107 q.2.2.2) _ _)
  · rintro (_ | w)
    exacts [.mono y.zero_le (.const 0), (w674448 e w.1 (w881250 w.2).1).mono (by omega)]
  · exact (m1 _ _).trans (congrArg θ (funext fun i => (bG _).1))
  · exact (m1 _ _).trans (congrArg θ (funext fun i => mul_eq_one_comm.1 (bG _).1))
  · rintro (_ | w)
    exacts [abs_zero.le.trans y.cast_nonneg, ((w881250 w.2).2 _).trans w739879]
  · rw [m1]
    refine (w685942 x ζ).trans (congrArg θ (funext fun i => Matrix.ext fun a a' => ?_))
    rw [Pi.mul_apply, Finset.mul_sum, Matrix.sum_apply]
    refine (w396842 _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_smul_comm, Matrix.smul_apply, ← w327731]
    rfl
  · obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option (Fin n × μ) =>
      |fderiv ℝ (fun x : κ → ℝ => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) x ζ|
    refine ⟨o, (w685942 x ζ).symm ▸ w114276 (by positivity) fun i a a' => (w236842 _ _ a a').trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ => (congrArg abs (w252626
      ((((w920401.A.w356135.1 I L b b).2.2.2.2.2.2.2 hL).1 _ (w881250 l).1).1 1) _ x ζ)).ge.trans (ho (some (i, l))))
      b.cast_nonneg).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul h1 (hμ.trans h1)).trans (by omega))) (abs_nonneg _)
  have w253539 : 65536 ≤ y := w641148
  have t1 : (y ^ 12) ^ y ≤ w160848.w731930 2 y := w160848.w699019 (k := 0) (c := 1) w641148 (by norm_num)
    (w160848.up w641148 (by norm_num) le_rfl) (pow_one _).ge
  have t2 : (y ^ 2) ^ (2 * y + 1) ≤ w160848.w731930 2 y := w160848.w699019 (k := 0) (c := 2) w641148 (by norm_num)
    (w160848.up w641148 (by norm_num) le_rfl) (show _ ≤ y ^ 2 by nlinarith)
  rw [w284523, w284523, e1]
  refine w160848.up (c := 2) w641148 (by norm_num) ((Nat.mul_le_mul (t1.trans (w160848.w249048 (by omega) y))
    ((w160848.w566885 c (max_le t2 (le_trans (by omega) (w160848.w765902 2 y)))).trans_eq (w160848.w506559 c 2 y))).trans (sq _).ge)

end w299695.w933413
