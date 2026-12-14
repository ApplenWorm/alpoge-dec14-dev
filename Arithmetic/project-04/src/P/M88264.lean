module

public import P.M90576
public import P.M52795

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w904143
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w783438 (s : OnePoint K) : (w004295 s).det ≠ 0 := by rw [w554659]; exact one_ne_zero

theorem w972463 (c : v174840 M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem w221066 (c : v174840 M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem w009024 {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.v933416 a = ((n : ℝ≥0) • x).v933416 (n * a) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [w560912.w927538 hn', w560912.w328518, w560912.w328518, w560912.w927538 hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : w657597 M) {c c' : v174840 M}
include hg

theorem w514251 (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.w467236 g c' = 𝔟.w467236 g c :=
  𝔟.w535311 hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem w624657 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : v174840 M) :
    (𝔟.w091073 γ).w467236 (w004295 s) c = 𝔟.w467236 (w004295 (γ • s)) c := by
  have det : (w004295 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (w783438 _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := w199244 γ s
  have zero := (w068609 (γ • s) (γ • s)).2 rfl
  have w684590 : (w004295 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (v749107 s).1 +
      (w004295 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (v749107 s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination w004295 (γ • s) 0 0 * h₁ + w004295 (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (w004295 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • w004295 s 0 := by
    generalize w004295 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at w684590
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [v749107, w004295] using w684590, by simp [w004295]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [w004295], ?_⟩)⟩
      simpa [v749107, w004295] using eq_neg_of_add_eq_zero_right w684590
  rw [← 𝔟.w624657 (w783438 _) c γ]
  exact ((𝔟.w091073 γ).w535311 (w783438 s) c det ha c 0 (by simp) (by simp)).symm

end w904492.w904143
end w357961
