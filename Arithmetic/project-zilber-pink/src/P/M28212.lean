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

theorem w613315 (y : M.F) : w478944 c.z c.z' (c.w954380.w392085 y) :=
  c.w224517.w083920.1 fun a => by rw [w322504.w976979.w120855]; exact c.w560988 _

theorem w418184 (y : M.F) : w560912.w746031 c.z c.z' (c.w954380.w392085 y ⊞₂ c.z') :=
  c.w224517.w867545 (c.w224517.w083920.2 (w613315 c y)) c.w224517.w190929

theorem w374423 {y : M.F} {S : ℕ} (hy : w327685 y S) : w327685 (c.w954380.w392085 y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [w322504.w976979.w120855]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.w954380.w572680 Unit
  · rw [hy.2.2]; exact c.w044499 Unit

variable {n : ℕ} {N L : ℤ}

private theorem w495399 {U : M.Sub Unit} (hU : w560912.w911999 c.z c.z' U) :
    w322504.w553964 (M := M) (v288850 𝔟 g c ⊓ U) ≤ w322504.w553964 (M := M) (𝔟.w467236 g c ⊓ U) := by
  rw [← (swap c).w947992 Unit, w069220]
  refine w322504.w168669 (le_inf ((swap c).w419972 Unit inf_le_left) ?_)
  exact ((swap c).w419972 Unit inf_le_right).trans ((swap c).w926285 (w233299.2 hU)).le

omit hg in
private theorem w273556 {y y' : M.F} {S S' : ℕ} (hy : w327685 y S) (hy' : w327685 y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : w247121 (v512875 y) n N ≤ w247121 (v512875 y') n N' :=
  w701747 fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · rw [w129404 hy' h']; exact le_top
    · rw [w876114 hy (by omega)]; exact bot_le

include hg

private theorem w674681 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    w322504.w553964 (v762676 𝔟 (v512875 c.z) g n N) - w322504.w553964 (v762676 𝔟 (v512875 c.z) g n (N + 1)) = 𝔟.v857391 := by
  have e : v762676 𝔟 (v512875 c.z) g n N ⊓ w247121 (v512875 c.z) n (N + 1) = v762676 𝔟 (v512875 c.z) g n (N + 1) := by
    rw [v762676, v762676, inf_assoc, inf_eq_right.2 (w332834 (w394216 _) n N)]
  rw [← e, ← w053473 (w570909 𝔟 _), w584128 𝔟 hg h₀ h₁, w383007 𝔟 hg]

private theorem w076527 (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    w322504.w553964 (v762676 𝔟 (v512875 c.z) g n N) - w322504.w553964 (v762676 𝔟 (v512875 c.z) g n (N + D)) = D * 𝔟.v857391 := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    rw [← add_assoc]
    linarith [w674681 hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega), ih (by omega)]

private theorem w553111 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    w322504.w553964 (M := M) (v762676 𝔟 (v512875 y) g n L ⊓ w247121 (v512875 c.z) n N) -
        w322504.w553964 (M := M) (v762676 𝔟 (v512875 y) g n L ⊓ w247121 (v512875 c.z) n (N + 1)) ≤
      w322504.w553964 (M := M) (𝔟.w467236 g c ⊓ v512875 (c.w954380.w392085 y ⊞₂ c.z') (L - N)) := by
  have hY : v762676 𝔟 (v512875 y) g n L ⊓ w247121 (v512875 c.z) n N ≤ w247121 (v512875 c.z) n N := inf_le_right
  rw [← inf_eq_right.2 (w332834 (w394216 _) n N), ← inf_assoc, ← w053473 hY]
  refine (w322504.w168669 (le_inf ?_ ?_)).trans (w495399 𝔟 c (w418184 c y _))
  · rw [← w584128 𝔟 hg h₀ h₁]
    exact w863920 (inf_le_inf_right _ inf_le_left)
  · refine v747052.Sub.w876561 fun v w573381 => ?_
    obtain ⟨x, hx, rfl⟩ := (w737068 hY).1 w573381
    have hy := w164950.1 ((inf_le_left.trans (w570909 𝔟 (v512875 y))) hx)
    have hz := w164950.1 (hY hx)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := w560912.w570824 (c.w954380.w392085 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact v747052.Sub.w319274 h ⟨w985726 (hy i) (hz i), w920194 c _ _⟩

theorem w165202 {y : M.F} {S : ℕ} (hy : w327685 y S) :
    𝔟.v748064 g y - 𝔟.v748064 g c.z ≤ w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.w467236 g c
  set w := c.w954380.w392085 y ⊞₂ c.z'
  have hw : w327685 w D := ((w374423 c hy).box c.w318804).mono (by omega)
  have w821795 : ∀ {x : M.F} {P : ℕ}, w327685 x P → P ≤ T →
      𝔟.v748064 g x = w322504.w553964 (v762676 𝔟 (v512875 x) g (2 * T) T) - T * 𝔟.v857391 := fun hx hP => by
    rw [w657597.w588048 hg 𝔟 (hx.mono hP), w657597.w625229, w403391]; rfl
  rw [w821795 hy (by omega), w821795 c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    w322504.w553964 (M := M) (v762676 𝔟 (v512875 y) g (2 * T) T ⊓ w247121 (v512875 c.z) (2 * T) ((T : ℤ) - D + k))
  have w085608 : f 0 = w322504.w553964 (v762676 𝔟 (v512875 y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((w570909 𝔟 (v512875 y)).trans
      (w273556 hy c.int (N := T) (N' := T - D) (by omega)))]
  have w900527 : f (2 * D) = w322504.w553964 (v762676 𝔟 (v512875 c.z) g (2 * T) (T + D)) := by
    simp only [f, v762676]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (w273556 c.int hy (by omega))]
  have w721853 : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ w322504.w553964 (M := M) (φ ⊓ w.step ((D : ℝ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := w553111 hg 𝔟 c (n := 2 * T) (N := (T : ℤ) - D + k) (L := T) y (by omega)
      (by push_cast; omega)
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rwa [v512875, show (((T : ℤ) - (T - D + k) : ℤ) : ℝ) = (D : ℝ) - k by push_cast; ring] at h
  have sum := Finset.sum_le_sum w721853
  have w986246 := hw.w649972 φ
  rw [Finset.sum_range_sub', w085608, w900527] at sum
  rw [w304464 hg] at w986246
  linarith [w076527 hg 𝔟 c (n := 2 * T) (N := T) (by omega) D (by push_cast; omega)]

open MeasureTheory Filter Topology

private theorem w434367 (y y' : M.F) : 𝔟.v748064 g y - 𝔟.v748064 g y' ≤ √𝔟.v857391 * dist y y' := by
  refine le_of_tendsto ((w657597.w596960 hg 𝔟 y).sub (w657597.w596960 hg 𝔟 y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : w225675 (w560912.v777704 (𝔟.w324956 g q)) = √(q * 𝔟.v857391) := by
    rw [← Real.sqrt_sq (w603083 _), w560912.w626534, w322504.w230914, w657597.w476950 𝔟 hg]
  have hb : dist (w459726 y q) (w459726 y' q) = √q * dist y y' := by
    rw [← Real.sqrt_sq dist_nonneg, w070130, Real.sqrt_mul hq'.le, Real.sqrt_sq dist_nonneg]
  have h := w000746 (w560912.v777704 (𝔟.w324956 g q)) (w459726 y q) (w459726 y' q)
  rw [ha, hb, Real.sqrt_mul hq'.le, w044525, w044525 (w560912.v777704 _) (w459726 y' q), mul_mul_mul_comm,
    Real.mul_self_sqrt hq'.le] at h
  rw [div_sub_div_same, sub_sub_sub_cancel_right, div_le_iff₀ hq']
  linarith

private theorem w646739 (x : M.F) :
    Monotone fun θ : ℝ => 𝔟.v748064 g ((x.v933416 θ).v189190 1 0 one_pos) :=
  fun θ θ' h => w657597.v177768 hg 𝔟 fun a => by
    simp only [w560912.w722726, w560912.w328518]
    exact x.anti (by linarith)

omit hg in
private theorem w078639 (x : M.F) (θ : ℝ) :
    c.w954380.w392085 ((x.v933416 θ).v189190 1 0 one_pos) =
      ((c.w954380.w392085 x).v933416 θ).v189190 1 0 one_pos := by
  ext a
  simp only [w322504.w976979.w120855, w560912.w722726, w560912.w328518]

omit hg in
private theorem w828933 (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    w327685 (((y.v311397 A).v933416 θ).v189190 1 0 one_pos) (A + 1) := by
  have hA := w560912.w750666 y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [w560912.w722726, w560912.w328518]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem w030233 (y : M.F) : w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 y ⊞₂ c.z') =
    (w657597.const (𝔟.w467236 g c)).v748064 g (c.w954380.w392085 y) + w530770 (w560912.v777704 (𝔟.w467236 g c)) c.z' := by
  rw [w657597.w058401 hg]
  exact w478944.w828581 c.w224517.symm (w613315 c y).symm (w112733 𝔟 g c).symm

private theorem w104543 (y : M.F) (A : ℕ) :
    𝔟.v748064 g (y.v311397 A) - 𝔟.v748064 g c.z ≤
      w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 (y.v311397 A) ⊞₂ c.z') := by
  have i₁ := (w646739 hg 𝔟 (y.v311397 A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have i₂ := (w646739 hg (w657597.const (𝔟.w467236 g c)) (c.w954380.w392085 (y.v311397 A)))
    |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
    (i₂.add (intervalIntegrable_const (c := w530770 (w560912.v777704 (𝔟.w467236 g c)) c.z'))) fun θ hθ => by
      rw [← w078639, ← w030233 hg 𝔟 c]
      exact w165202 hg 𝔟 c (w828933 y A hθ)
  rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const,
    intervalIntegral.integral_add i₂ intervalIntegrable_const, ← w657597.w527598 hg,
    ← w657597.w527598 hg] at h
  rw [w030233 hg 𝔟 c]
  simpa using h

theorem w845308 (y : M.F) :
    𝔟.v748064 g y - 𝔟.v748064 g c.z ≤ w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 y ⊞₂ c.z') := by
  set φ := 𝔟.w467236 g c
  set k := √𝔟.v857391 + w225675 (w560912.v777704 φ)
  have bound : ∀ A : ℕ, 𝔟.v748064 g y - 𝔟.v748064 g c.z - w530770 (w560912.v777704 φ) (c.w954380.w392085 y ⊞₂ c.z') ≤
      k * dist y (y.v311397 A) := fun A => by
    have h₁ := w434367 hg 𝔟 y (y.v311397 A)
    have h₂ := w104543 hg 𝔟 c y A
    rw [w030233 hg 𝔟 c, w657597.w058401 hg] at h₂ ⊢
    have h₃ := w000746 (w560912.v777704 φ) (c.w954380.w392085 (y.v311397 A)) (c.w954380.w392085 y)
    have h₄ := c.w954380.w178083.dist_le_mul (y.v311397 A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.v311397 A)] at h₄
    nlinarith [w603083 (w560912.v777704 φ)]
  have lim := (w560912.w829514 y).const_mul k
  rw [mul_zero] at lim
  exact sub_nonpos.1 (ge_of_tendsto' lim bound)

end w904492.w122954
end w357961
