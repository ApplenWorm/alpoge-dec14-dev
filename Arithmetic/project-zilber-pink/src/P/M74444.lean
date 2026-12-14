import P.M19028
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)
section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
end
variable {D : w063846} {M w : ℕ} {y : w295602 D.n ℝ} (c : w122178 D)
omit c in
theorem w932845 (ch : N.w722121) (w109143 : N.w781405) (hc : Lie.w725101) (ce : Lie.w264051) (fr : Lie.w846000) (lv : F.w249175) (cn : w731612) (w130284 : v783488.w832119) (w097175 : v783488.v824674)
    (w541791 : w383603) (w321856 : v715206.w546966) (w419095 : w777587) (wz : w234091.w023450) (he : w177841) (w925231 : w006228) (dg : w714418) (w302158 : w400219) : w150510 := fun n => by
  obtain ⟨c₁, -, H⟩ := w302158 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d w579066 fs h k hk y hy g w836701 => ?_⟩
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (w246104 w925231 p d h hy)
  obtain ⟨μ, hμ⟩ := w906098 c hc ce w097175 w925231 wz he p d w579066 (fun i => (fs i).1.1) h hy n0
  obtain ⟨w802905, w538570, w179563, w413218⟩ := w961761 c hy
  obtain ⟨G, g1, g2, w731638⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ w802905 w538570 w179563 w413218 (by positivity) (fun i => by
    have f : D.w387038 M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(w902096 D).sub_mem ((w902096 D).smul_mem (fs i).1 _)
      ((w902096 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := w609506 ch w109143 cn w541791 w321856 w419095 p d f
    exact w886602 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (v207317 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := w590036 c hy (v783488.w309628.w570589 c hc ce fr) g1
  have mG : w733344 y c G ∈ w902096 D := ⟨w090223 c g1.1, C, _, hC⟩
  have w327731 := (w846900 c w097175 hy g1.1).differentiableAt
  have w655906 := ((w846900 c w097175 hy (w719460 c w836701)).differentiableAt.fun_mul ((w327731.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => w384715 y c g z * (G z ^ 2)⁻¹) 0 = a at w655906
  have dA : Differentiable ℂ fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := w179563.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (w644568 c (x := x) (f := 0) m).1)
  have w636913 : w733344 y c (fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ w902096 D :=
    ⟨w090223 c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => w255142 c (y := y) (G := fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖w733344 y c (fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize w733344 y c (fun z => w384715 y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at w636913 hA hC'
  have w005041 := mul_mem (_root_.pow_mem mG 2) w636913
  obtain ⟨f1, f2, w207706⟩ := H D hn M ((v426578 D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d w005041.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : v426578 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, w810138.w478944 (s x) (s y) → ∀ γ ∈ D.w499190 M, v089970 γ x ≠ y → w733344 y c G (v089970 γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := w893910 (v783488.w851393.w206181 i) m
    refine w731638 _ (w644568 c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(w644568 c m').2, show s (v089970 γ x) j = _ from (fs j).2 γ i x m, show s (v089970 γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have w617143 : ∀ γ : D.w499190 M, γ ≠ 1 → w733344 y c G (v089970 γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (v456095 lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, w964983.v276258 D 1 k f x = f x := fun f x m => by
    rw [w964983.v276258, v834731, show v930430 D 1 = 1 from w533388, w827375 cn m, one_pow, div_one]
  have w702372 : ∀ f, w384715 y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (w644568 c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [w617143 γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← w702372 A, hA _ w413218, w733344, sub_self, map_zero, add_zero, w702372]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ v783488.w505966.v814383 c hc ce v
    have w942729 := fun γ : D.w499190 M => fun f m => ((w042690 cn w130284 lv D).2.2 γ k f (v783488.w851393.w206181 γ.2)).1 m
    have fd : ∀ f, D.w750543 f → v592540 D (c.B *ᵥ u) f y = fderiv ℂ (w384715 y c f) 0 u := fun f o => by rw [w193957 c o hy, w175668]
    have w309973 := fun f (o : D.w750543 f) => (w846900 c w097175 hy (w719460 c o)).differentiableAt.hasFDerivAt
    refine ((w207706 y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (w942729 γ _ w005041).1, (((w309973 _ (w736802 c (v783488.w851393.w206181 γ.2) mG).1).pow 2).fun_mul (w309973 _ (w942729 γ _ w636913).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (w384715 y c (w964983.v276258 D γ k (w733344 y c G ^ 2 * A))) _ 0).fderiv,
        w702372, w617143 γ q]
      simp
    rw [fd _ (w942729 1 _ w005041).1, fd _ w836701, ((w327731.hasFDerivAt.pow 2).fun_mul w655906 |>.congr_of_eventuallyEq
      ((w327731.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (w384715 y c g) _ 0).fderiv,
      ((w327731.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (w384715 y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((w802905.eventually_mem w413218).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (w255142 c m) (hA z m))) :
          HasFDerivAt (w384715 y c (w964983.v276258 D (1 : D.w499190 M) k (w733344 y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← w963817, inv_mul_cancel, v834731]⟩]
end w581521.w926680.J
