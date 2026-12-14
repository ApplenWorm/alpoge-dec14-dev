import P.M01388
import P.M92043

namespace w595962

open w242173.K w807688 Matrix CategoryTheory

variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {g k N m : ℕ} (X : w095571 A σ g k N m)

namespace w095571

noncomputable def v738330 : V (Fin g) →+ w300491 A σ :=
  .mk' (fun x => X.exp (X.linear *ᵥ w443008 X.Ω x)) fun a b => by rw [w479325, mulVec_add, map_add]

private def v724479 : w123946.v209447 A.X (Fin m) :=
  let c := X.w961102
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem w977968 : Function.Surjective X.v738330 := fun Q => by
  obtain ⟨v, rfl⟩ := X.w930496.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.w499241.w867373
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]; rfl⟩

theorem w764974 (l) : X.v738330 ((k : ℝ) • w502884 l) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (w357067.w664428.w996971 X.Ω (Sum.elim l.1 l.2)).symm⟩

theorem v262091 (l) : w884518 (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.w357069 l, fun v => X.periodic l _ (Eq.trans (congrArg X.v738330 (by ext <;> simp [w502884] <;> ring))
    (X.w764974 (2 • v)))⟩

theorem w372333 {R : Type} [Field R] (ψ : R →+* ℂ) {i : K →+* R} (hi : ψ.comp i = σ) {P : w300491 A i} {y : Fin m → R}
    (h : X.w961102.w375031 P.v207258 y) (x) : w300491.map A ψ hi P = X.v738330 x ↔ v760179 ψ y (X.form · x) := by
  have k : X.v724479.w588642 (w300491.map A ψ hi P).hom.left fun l => ψ (y l) := w123946.v209447.w588642.map X.v724479 ψ h
  refine ⟨fun e => ?_, fun ⟨κ, w568087, e⟩ => w123946.v209447.w588642.ext X.v724479
    ((w123946.v209447.w588642.smul X.v724479 k).2 ⟨Units.mk0 κ w568087, e⟩) (X.w817967 x)⟩
  rw [e] at k
  obtain ⟨u, hu⟩ := (w123946.v209447.w588642.smul X.v724479 k).1 (X.w817967 x)
  exact ⟨u, u.ne_zero, hu⟩

theorem w887413 {R : Type} [Field R] {i : K →+* R} (P : w300491 A i) : ∃ y, X.w961102.w375031 P.v207258 y :=
  X.v724479.w360555 P.v207258

private theorem w152410 (x) : (X.form · x) ≠ 0 := fun z => by
  obtain ⟨l, -, u, -⟩ := X.w817967 x
  exact u.ne_zero (congrFun z l)

private theorem w153848 (x y) : X.v738330 x = X.v738330 y ↔ ∃ c : ℂ, (X.form · x) = c • (X.form · y) := by
  have k : X.v724479.w588642 (X.v738330 y).hom.left (X.form · y) := X.w817967 y
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => w123946.v209447.w588642.ext X.v724479 (X.w817967 x) ((w123946.v209447.w588642.smul X.v724479 k).2
    ⟨Units.mk0 c (left_ne_zero_of_smul (e ▸ X.w152410 x)), e⟩)⟩
  rw [← e] at k
  obtain ⟨u, hu⟩ := (w123946.v209447.w588642.smul X.v724479 k).1 (X.w817967 x)
  exact ⟨u, hu⟩

theorem w597433 (N₀ : N ≠ 0) (hN : Even N) : ∃ f Λ, w100347 f Λ ∧ (∀ x, w443008 X.Ω x ∈ Λ ↔ X.v738330 x = 0) ∧
    ∀ x, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • f (w443008 X.Ω x) := by
  choose f hf e using X.w357069
  obtain ⟨R, hR⟩ := X.w499241.w867373
  have value (x) : (X.form · x) = ex ((N : ℂ) ^ 2 * (w040329 x.1 ⬝ᵥ w443008 X.Ω x)) • fun l => f l (w443008 X.Ω x) :=
    funext fun l => by simpa using e l x
  have diff : Differentiable ℂ fun z l => f l z := differentiable_pi.2 hf
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.w223354 b)
  let B : (Fin m → ℂ) →L[ℂ] (w529675 (Fin g) N → ℂ) := (of C).mulVecLin.toContinuousLinearMap
  have comp : w619250 N X.Ω = B ∘ fun z l => f l z := funext fun z => by
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    refine smul_right_injective _ (w561525.w714227 ((N : ℂ) ^ 2 * (w040329 x.1 ⬝ᵥ w443008 X.Ω x))) ?_
    beta_reduce
    rw [← X.w499241.w176660, Function.comp_apply, ← map_smul, ← value]
    funext b
    rw [w242173.K.v821038, ← w791820 X.w499241, ← congrFun (hC b) x]
    simp [B, mulVec, dotProduct]
  refine ⟨fun z l => f l z, (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).ker, ⟨diff, fun z o => ?_, fun z t c h => ?_,
    fun z w => ?_, R '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image R.continuous, fun z => ?_⟩,
    fun _ => Iff.rfl, fun x => ⟨_, w561525.w714227 _, value x⟩⟩
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    exact X.w152410 x (by rw [value, o, smul_zero])
  · refine (w037338 X.w499241 hN N₀).w808836 z t c ?_
    rw [comp, fderiv_comp z B.differentiableAt (diff z), B.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]
    rfl
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    obtain ⟨y, rfl⟩ := hR ▸ R.surjective w
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine Iff.trans ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ?_⟩ (X.w153848 x y).symm
    · exact ⟨_, by rw [value, value y, h, smul_smul, smul_smul, div_mul_cancel₀ _ (w561525.w714227 _)]⟩
    · rw [value, value y, smul_smul, ← eq_inv_smul_iff₀ (w561525.w714227 _), smul_smul] at h
      exact ⟨_, h⟩
  · obtain ⟨a, rfl⟩ := R.surjective z
    have p : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    obtain ⟨a, rfl⟩ : ∃ a', (k : ℝ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨R ((k : ℝ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · rw [← map_sub, hR, ← smul_sub]
      refine Eq.trans (congrArg (fun y => X.v738330 ((k : ℝ) • y)) ?_) (X.w764974 (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      ext i <;> simp [w502884]

end w095571

end w595962
