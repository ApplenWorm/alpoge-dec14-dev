module

public import P.M64867
public import P.M77897
public import P.M26432

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : w657597 M) (c : v174840 M)

theorem w613315 (y : M.F) : w478944 c.z c.z' (c.w954380.w392085 y) := (c.w224517.w584887 _).1 fun _ => c.w560988 _

theorem w418184 (y : M.F) : w560912.w746031 c.z c.z' (c.w954380.w392085 y ⊞₂ c.z') :=
  (c.w224517.w584887 _).2 (w478944.box c.w224517 (w613315 c y) (w216329 (swap c).w224517).symm)

theorem w374423 {y : M.F} {S : ℕ} (hy : w327685 y S) : w327685 (c.w954380.w392085 y) S :=
  ⟨fun a => congrArg (c.w888118 Unit) (hy.1 a), (congrArg (c.w888118 Unit) hy.2.1).trans (c.w601996 _),
    (congrArg (c.w888118 Unit) hy.2.2).trans (c.w044499 _)⟩

private theorem w495399 {U : M.Sub Unit} (hU : w560912.w911999 c.z c.z' U) :
    w322504.w553964 (M := M) (v288850 𝔟 g c ⊓ U) ≤ w322504.w553964 (M := M) (𝔟.w467236 g c ⊓ U) := by
  rw [← (swap c).w947992, w069220]
  refine w322504.w168669 (le_inf ((swap c).w419972 _ inf_le_left) ?_)
  exact ((swap c).w419972 _ inf_le_right).trans ((swap c).w926285 (w233299.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem w674681 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    w322504.w553964 (v762676 𝔟 (v512875 c.z) g n N) - w322504.w553964 (v762676 𝔟 (v512875 c.z) g n (N + 1)) = 𝔟.v857391 := by
  rw [← w383007 𝔟 hg c, ← w584128 𝔟 hg h₀ h₁, w053473 (w570909 _ _), v762676, inf_assoc,
    inf_eq_right.2 (w332834 (w394216 _) _ _), v762676]

private theorem w076527 (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    w322504.w553964 (v762676 𝔟 (v512875 c.z) g n N) - w322504.w553964 (v762676 𝔟 (v512875 c.z) g n (N + D)) = D * 𝔟.v857391 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := w674681 hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem w553111 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    w322504.w553964 (M := M) (v762676 𝔟 (v512875 y) g n L ⊓ w247121 (v512875 c.z) n N) -
        w322504.w553964 (M := M) (v762676 𝔟 (v512875 y) g n L ⊓ w247121 (v512875 c.z) n (N + 1)) ≤
      w322504.w553964 (M := M) (𝔟.w467236 g c ⊓ v512875 (c.w954380.w392085 y ⊞₂ c.z') (L - N)) := by
  have w189907 := w053473 (S := v762676 𝔟 (v512875 y) g n L ⊓ w247121 (v512875 c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (w332834 (w394216 _) _ _)] at w189907
  rw [← w189907]
  refine (w322504.w168669 (le_inf ?_ ?_)).trans (w495399 𝔟 c (w418184 c y _))
  · exact (w863920 (inf_le_inf_right _ inf_le_left)).trans (w584128 𝔟 hg h₀ h₁).le
  · refine w876561 fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (w737068 inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := w560912.w570824 (c.w954380.w392085 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact w319274 box (w362631.2 ⟨w985726 (w164950.1 hx.1.2 i) (w164950.1 hx.2 i), w920194 c _ _⟩)

omit hg in
private theorem w273556 {y y' : M.F} {S S' : ℕ} (hy : w327685 y S) (hy' : w327685 y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : w247121 (v512875 y) n N ≤ w247121 (v512875 y') n N' := w701747 fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [w876114 hy hi]; exact bot_le
  · rw [w129404 hy' (by omega)]; exact le_top

theorem w165202 {y : M.F} {S : ℕ} (hy : w327685 y S) :
    𝔟.v748064 g y - 𝔟.v748064 g c.z ≤ w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => w322504.w553964 (M := M) (v762676 𝔟 (v512875 y) g (2 * L) L ⊓ w247121 (v512875 c.z) (2 * L) (L - D + i))
  have first : F 0 = w322504.w553964 (v762676 𝔟 (v512875 y) g (2 * L) L) :=
    congrArg w322504.w553964 (inf_eq_left.2 ((w570909 _ _).trans (w273556 hy c.int (by omega))))
  have last : F (2 * D) = w322504.w553964 (v762676 𝔟 (v512875 c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, v762676]
    rw [inf_assoc, inf_eq_right.2 (w273556 c.int hy (by omega))]
  have w470268 : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      w322504.w553964 (M := M) (𝔟.w467236 g c ⊓ (c.w954380.w392085 y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [w597385 _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact w553111 hg 𝔟 c y (by omega) (by omega)
  have steps := w076527 hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := w327685.w649972 (hD ▸ (w374423 c hy).box c.w318804) (𝔟.w467236 g c)
  rw [w304464 hg] at total
  rw [𝔟.w588048 hg (hy.mono (R' := L) (by omega)), 𝔟.w588048 hg (c.int.mono (R' := L) (by omega)),
    w657597.w625229, w657597.w625229, w403391, w403391]
  simp only [v762676] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem w434367 (y y' : M.F) : 𝔟.v748064 g y - 𝔟.v748064 g y' ≤ √𝔟.v857391 * dist y y' := by
  have hr : 0 ≤ 𝔟.v857391 := w383007 𝔟 hg ⟨0, 0, 0, w360789 0, w327685.v665726⟩ ▸ w322504.w847496 _
  refine le_of_tendsto ((𝔟.w596960 hg y).sub (𝔟.w596960 hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : w225675 (w560912.v777704 (𝔟.w324956 g q)) * dist (w459726 y q) (w459726 y' q) = √𝔟.v857391 * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (w603083 _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, w560912.w626534, w322504.w230914, 𝔟.w476950 hg, w070130, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, w044525, w044525 (w459726 y' q)]
  exact w000746 _ _ _

private theorem w516575 : Continuous (𝔟.v748064 g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.v857391 fun y y' => sub_le_iff_le_add'.1 (w434367 hg 𝔟 y y')).continuous

private theorem w899145 (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.v748064 g ((x.v933416 θ).v189190 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.v177768 hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem w828933 (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    w327685 (((y.v311397 A).v933416 θ).v189190 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.v311397 A).v933416 θ).v189190 1 0 one_pos).step m = (y.v311397 A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, w560912.w664324, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, w560912.w664324, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem w030233 (y : M.F) : w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 y ⊞₂ c.z') =
    (w657597.const (𝔟.w467236 g c)).v748064 g (c.w954380.w392085 y) + w530770 (w560912.v777704 (𝔟.w467236 g c)) c.z' := by
  rw [w657597.w058401 hg]
  exact w478944.w828581 (swap c).w224517 (w613315 c y).symm (w478944.symm (w112733 𝔟 g c))

private theorem w104543 (y : M.F) (A : ℕ) :
    𝔟.v748064 g (y.v311397 A) - 𝔟.v748064 g c.z ≤ w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 (y.v311397 A) ⊞₂ c.z') := by
  have int := w899145 hg (w657597.const (𝔟.w467236 g c)) (c.w954380.w392085 (y.v311397 A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (w899145 hg 𝔟 (y.v311397 A))
    (int.add (intervalIntegrable_const (c := w530770 (w560912.v777704 (𝔟.w467236 g c)) c.z' + 𝔟.v748064 g c.z))) fun θ hθ => by
      have := w165202 hg 𝔟 c (w828933 y A hθ)
      rw [w030233 hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← w657597.w527598 hg,
    ← w657597.w527598 hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [w030233 hg]
  linarith

theorem w845308 (y : M.F) :
    𝔟.v748064 g y - 𝔟.v748064 g c.z ≤ w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.v311397 A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using w560912.w829514 y)
  have w779923 : Continuous c.w954380.w392085 :=
    (w560912.w670827 _ (c.w954380.w554937 Unit) (c.w954380.w572680 Unit)).continuous
  have right : Continuous fun y => w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 y ⊞₂ c.z') :=
    w491093.comp (continuous_const.prodMk (w327532.comp (w779923.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((w516575 hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (w104543 hg 𝔟 c y)

end w904492.w122954
end w357961
