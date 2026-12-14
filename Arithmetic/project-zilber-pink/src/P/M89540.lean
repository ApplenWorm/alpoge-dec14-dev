import P.M89191

set_option autoImplicit false
noncomputable section
namespace w399838.w909238.w341589
open MvPolynomial Filter Topology
open w810138 (w478944)
variable {B κ μ : Type} {x y z : κ → ℂ} {k : ℕ} {a : μ → MvPolynomial κ ℂ}
theorem w603763 : w478944 x y → w478944 y x := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem v749107 : w478944 x y → w478944 y z → w478944 x z := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem v840495 {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Pi.one_apply, mul_one]
  ring
theorem w779527 (P : MvPolynomial μ ℂ) : eval x (bind₁ a P) = eval (v644959 a x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q u v => simp only [map_add, u, v]
  | mul_X P i u => simp only [map_mul, u, bind₁_X_right, eval_X, v644959]
section
variable (h : ∀ m, (a m).IsHomogeneous k)
include h
theorem w084188 (s : ℂ) (x : κ → ℂ) : v644959 a (s • x) = s ^ k • v644959 a x := funext fun m => v840495 (h m) s x
theorem w888275 : w478944 x y → w478944 (v644959 a x) (v644959 a y) := fun ⟨s, n, e⟩ => ⟨_, pow_ne_zero k n, e ▸ w084188 h s x⟩
theorem w726966 (w450000 : 0 < k) (X : Set B) (θ : B → κ → ℂ) : v644959 a '' w915899 X θ = w915899 X fun v => v644959 a (θ v) := Set.ext fun q => ⟨by
  rintro ⟨x, ⟨y, m, r⟩, rfl⟩
  exact ⟨y, m, w888275 h r⟩, fun ⟨y, m, s, n, e⟩ => by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s w450000
  exact ⟨_, ⟨y, m, t, ne_zero_pow w450000.ne' n, rfl⟩, (w084188 h t _).trans e.symm⟩⟩
end
theorem inv' {X : Set B} {θ : B → κ → ℂ} {p : B → μ → ℂ} (h : v601406 X θ p) {v} (m : v ∈ X) : ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (∀ q, w478944 (p v) q → eval q (P t) ≠ 0) ∧ ∀ y ∈ X, ∀ q, w478944 (p y) q →
      (∀ i, θ y i * eval q (P t) = θ y t * eval q (P i)) ∧ (eval q (P t) ≠ 0 → w478944 (θ y) (v644959 P q)) := by
  obtain ⟨-, t, e, P, a, b, c⟩ := h v m
  refine ⟨t, e, P, a, ?_, ?_⟩
  · rintro _ ⟨s, n, rfl⟩
    rw [v840495 (a t)]; exact mul_ne_zero (pow_ne_zero _ n) b
  rintro y u _ ⟨s, n, rfl⟩
  have d : ∀ i, θ y i * eval (s • p y) (P t) = θ y t * eval (s • p y) (P i) := fun i => by
    rw [v840495 (a t), v840495 (a i), mul_left_comm, (c y u).1 i, mul_left_comm]
  refine ⟨d, fun o => ?_⟩
  have := (c y u).2 (right_ne_zero_of_mul (v840495 (a t) s _ ▸ o))
  exact ⟨_, div_ne_zero o this, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm, d, mul_div_cancel_left₀ _ this]; rfl⟩
theorem w387650 {N : ℕ} {Φ : (Fin N → ℂ) → Fin N → ℂ} {v} (h : AnalyticAt ℂ Φ v) (i : ∀ w, fderiv ℂ Φ v w = 0 → w = 0) :
    ∃ J, AnalyticAt ℂ J (Φ v) ∧ (∀ᶠ u in 𝓝 v, J (Φ u) = u) ∧ ∀ᶠ u in 𝓝 (Φ v), Φ (J u) = u := by
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℂ Φ v).toLinearMap ((injective_iff_map_eq_zero _).2 i)).toContinuousLinearEquiv
  have d : HasFDerivAt Φ (L : _ →L[ℂ] _) v := h.differentiableAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have c : ContDiffAt ℂ ⊤ Φ v := h.contDiffAt
  exact ⟨_, (c.to_localInverse d (by simp)).analyticAt, (c.hasStrictFDerivAt' d (by simp)).eventually_left_inverse,
    (c.hasStrictFDerivAt' d (by simp)).eventually_right_inverse⟩
theorem v532100 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (v w : E) : ∃ l : ℂ → E, l 0 = v ∧ HasDerivAt l w 0 :=
  ⟨fun t => v + t • w, by simp, by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add v⟩
theorem v597811 {f : ℂ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) (e : ∀ᶠ t in 𝓝 0, f t = 0) : d = 0 :=
  h.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq e)
variable [Fintype κ]
theorem v505063 {γ : ℂ → κ → ℂ} (h : HasDerivAt γ y 0) (P : MvPolynomial κ ℂ) :
    HasDerivAt (fun t => eval (γ t) P) (∑ i, eval (γ 0) (pderiv i P) * y i) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add P Q a b => simpa [add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, eval_X]
    convert a.fun_mul (hasDerivAt_pi.1 h i) using 1
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Pi.single_apply,
      apply_ite (eval (γ 0)), map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      mul_right_comm]
theorem w664255 {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (c : ℂ) : ∑ i, eval x (pderiv i P) * (c * x i) = c * k * eval x P := by
  have := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at this
  rw [mul_assoc, ← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
variable [Fintype μ]
theorem w503189 (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : AnalyticAt ℂ (v644959 a) x :=
  analyticAt_pi_iff.2 fun m => AnalyticOnNhd.eval_mvPolynomial (a m) x trivial
theorem v392561 {X : Set B} {θ : B → κ → ℂ} (w450000 : 0 < k) (h : ∀ m, (a m).IsHomogeneous k) (w136914 : v601406 X θ fun v => v644959 a (θ v)) :
    w767388 (w915899 X θ) (w915899 X fun v => v644959 a (θ v)) k a := ⟨h, w726966 h w450000 X θ, fun x ⟨y, m, r⟩ x' ⟨y', m', r'⟩ e => by
  obtain ⟨t, -, P, -, b, c⟩ := inv' w136914 m
  have n := b _ (w888275 h r)
  exact v749107 (w603763 r) (v749107 ((c y m _ (w888275 h r)).2 n) (v749107 (w603763 ((c y' m' _ (v749107 (w888275 h r') (w603763 e))).2 n)) r')), fun x ⟨y, m, r⟩ w u v => by
  obtain ⟨t, -, P, -, b, c⟩ := inv' w136914 m
  obtain ⟨l, rfl, d⟩ := v532100 x w
  have n := b _ (w888275 h r)
  have d1 : HasDerivAt (fun t => v644959 a (l t)) 0 0 := hasDerivAt_pi.2 fun m => (v505063 d (a m)).congr_deriv (v m)
  have d2 : ∀ i, HasDerivAt (fun t => eval (v644959 a (l t)) (P i)) 0 0 := fun i => (v505063 d1 (P i)).congr_deriv (by simp)
  have e : ∀ i x, eval x (MvPolynomial.X i * bind₁ a (P t) - MvPolynomial.X t * bind₁ a (P i)) =
      x i * eval (v644959 a x) (P t) - x t * eval (v644959 a x) (P i) := fun i x => by simp only [map_sub, map_mul, eval_X, w779527]
  have e1 : ∀ i, w i * eval (v644959 a (l 0)) (P t) = w t * eval (v644959 a (l 0)) (P i) := fun i => by
    have := v505063 d (MvPolynomial.X i * bind₁ a (P t) - MvPolynomial.X t * bind₁ a (P i))
    rw [u _ fun x ⟨y, m, s, o, r⟩ => (e i x).trans (by
      have := (c y m _ (w888275 h ⟨s, o, r⟩)).1 i
      generalize v644959 a x = q at this ⊢
      rw [r, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, this, mul_assoc, sub_self])] at this
    simp only [e] at this
    simpa [sub_eq_zero] using (((hasDerivAt_pi.1 d i).fun_mul (d2 t)).fun_sub ((hasDerivAt_pi.1 d t).fun_mul (d2 i))).unique this
  obtain ⟨s, o, e2⟩ := v749107 (w603763 r) ((c y m _ (w888275 h r)).2 n)
  have w694113 : ∀ i, w i = w t * s / eval (v644959 a (l 0)) (P t) * l 0 i := fun i => by
    rw [div_mul_eq_mul_div, eq_div_iff n, e1, mul_assoc]; exact congrArg _ (congrFun e2 i)
  generalize w t * s / eval (v644959 a (l 0)) (P t) = g at w694113
  obtain ⟨s', o', w033666⟩ := w888275 h r
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (w033666.trans_ne (smul_ne_zero o' (w136914 y m).1))
  have := v j
  simp only [w694113, w664255 (h j)] at this
  exact funext fun i => by
    rw [w694113, (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)).resolve_right (Nat.cast_ne_zero.2 w450000.ne'), zero_mul]; rfl⟩

end w399838.w909238.w341589
