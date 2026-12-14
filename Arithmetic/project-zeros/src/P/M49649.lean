module
public import P.M17947
public import P.M05482

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w925529 {ι : Type} [Fintype ι] {J J' X X' : M.Sub ι} (w513829 : J' ≤ J) (hX : X ≤ X') :
    w322504.w553964 (J' ⊓ X') - w322504.w553964 (J' ⊓ X) ≤ w322504.w553964 (J ⊓ X') - w322504.w553964 (J ⊓ X) := by
  have hm := w322504.w863387 (J ⊓ X) (J' ⊓ X')
  rw [inf_inf_inf_comm, inf_eq_right.2 w513829, inf_eq_left.2 hX] at hm
  linarith [w322504.w367611.monotone (sup_le (inf_le_inf_left J hX) (inf_le_inf_right X' w513829))]

theorem w636949 {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    w281695 (w768039 x) (w768039 y) t = w768039 fun j => w281695 (x j) (y j) t := by
  have hD (u v : J → M.F) : dist (w768039 u) (w768039 v) = √(∑ j, dist (u j) (v j) ^ 2) := by
    rw [← w758528, Real.sqrt_sq dist_nonneg]
  refine (w626702 ht (le_of_eq ?_) (le_of_eq ?_)).symm <;>
    simp only [hD, w525881 _ _ ht, w038080 _ _ ht, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1, Real.sqrt_sq (sub_nonneg.2 ht.2)]

theorem w717263 (z : M.F) (a : ℝ) (q : ℕ) : w459726 (z.v933416 a) q = (w459726 z q).v933416 a :=
  w560912.ext (funext fun b => by simp only [w560912.w328518, w894653, sub_right_comm])

namespace w657597
variable (𝔟 w359321 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K}

theorem w645846 (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.w446744 g (z.v933416 a) q = 𝔟.w446744 g z q + a * 𝔟.v857391 * q := by
  simp only [w446744, w717263, w560912.w129695, w560912.w489059, w322504.w230914, 𝔟.w476950 hg]
  ring

theorem w838609 (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).w446744 g z q = w530770 (w560912.v777704 S) z * q := by
  simp [w446744, w657597.w494597 S hg, w103794, w459726, w075336, ← Finset.sum_sub_distrib, w560912.w129695,
    w044525 z]
  ring

theorem w142708 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.w582301 g q z a ≤ 𝔟.w582301 g q z' a :=
  w322504.w367611.monotone (inf_le_inf_left _ (w096462 fun _ => h _))

theorem w919777 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.w446744 g z q ≤ 𝔟.w446744 g z' q := by
  rw [← sub_nonneg, w962616]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.w142708 q h a)

theorem w891151 (w028456 : w359321 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    w359321.w446744 g z' q - w359321.w446744 g z q ≤ 𝔟.w446744 g z' q - 𝔟.w446744 g z q := by
  rw [w962616, w962616]
  exact integral_mono (w974207 ..) (w974207 ..) fun a =>
    w925529 (w657597.w724590 w028456 g q) (w096462 fun _ => h _)

theorem w227638 {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.w446744 g' z q = 𝔟.w446744 g z q := by
  have hX (w : M.F) (b : ℝ) : Monotone fun i : ℕ => w.step (b - i) := fun i j hij =>
    w.anti (by gcongr)
  simp only [w628424, w582301, 𝔟.w770731 hg hg' h q (hX _ _)]

theorem w266440 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).w446744 g (w322504.w842033 φ hφ z) q = 𝔟.w446744 g z q := by
  rw [← sub_zero ((𝔟.hom φ).w446744 g _ q), ← (𝔟.hom φ).w314344 g q, ← w322504.w608777 φ hφ,
    w962616, w628424]
  congr 1 with b
  exact congrArg₂ _ (𝔟.w685026 φ hφ g q _) (𝔟.w685026 φ hφ g q _)

theorem w489567 (Λ : w143928 K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).w582301 (w004295 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.w582301 (w004295 (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  simp only [w582301, 𝔟.w496799 Λ s m, w560912.w927538 (mod_cast hq : (Λ.q : ℝ≥0) ≠ 0)]
  congr! 4 with r j
  push_cast
  field_simp
  ring

theorem w083448 (Λ : w143928 K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).w446744 (w004295 s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.w446744 (w004295 (Λ.up 1 s)) z m) := by
  set g' := w004295 (Λ.up 1 s)
  set F : ℝ → ℝ := fun b => 𝔟.w582301 g' m z b - 𝔟.w582301 g' m 0 b
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hF : Integrable F := 𝔟.w974207 g' m z 0
  have key : ∀ a, (𝔟.pull Λ).w582301 (w004295 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a -
      (𝔟.pull Λ).w582301 (w004295 s) (Λ.q * m) 0 a = ∑ r : Fin Λ.q, F ((a - (r : ℕ)) / Λ.q) := fun a => by
    simpa [F, w903466.v171606] using congrArg₂ (· - ·) (𝔟.w489567 Λ s m z a) (𝔟.w489567 Λ s m 0 a)
  have hr : ∀ r : ℝ, ∫ a, F ((a - r) / Λ.q) = Λ.q * ∫ b, F b := fun r => by
    rw [integral_sub_right_eq_self (fun a => F (a / Λ.q)) r, Measure.integral_comp_div F, abs_of_pos hq,
      smul_eq_mul]
  rw [w628424, w628424]
  simp_rw [key]
  rw [integral_finsetSum _ fun r _ => (hF.comp_div hq.ne').comp_sub_right _]
  simp [hr, F]

theorem w908084 {N : w322504.{0} K} {𝔠 : w657597 N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.w446744 g' z' q = 𝔟.w446744 g z q + m * q) :
    𝔠.v748064 g' z' = 𝔟.v748064 g z + m := by
  refine tendsto_nhds_unique (𝔠.w318974 hg' z') (((𝔟.w318974 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with q hq
  rw [h q, add_div, mul_div_cancel_right₀ _ (mod_cast hq)]

theorem w650788 : 𝔟.v857391 ≤ M.v296260 := by
  simpa [w322504.w038050, 𝔟.w476950 (g := (1 : Matrix (Fin 2) (Fin 2) K)) (by simp)] using
    w322504.w367611.monotone (le_top : 𝔟.w324956 1 1 ≤ ⊤)

end w657597
end w904492
end w357961
