module
public import P.M06328
public import P.M32328

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w551565
open w357961 w357961.w080701 w903466 v767560 w357961.w080701.w714229

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M)

theorem w128207 {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, v010796 B γ (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => (ω v • w714229.v957874 B γ v ⊞₂ β v • w714229.V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (w322081 N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + w225675 (v812354 p N y s) ^ 2 := by
  rw [w551565.w141797 B hγ hI N ω β hy s]
  have hV : w560912.w880964 (V B γ) (V' B γ) := w816516 B hγ
  set Y := v812354 p N y s with w850221
  set u := w827764 N ω s
  set δ := w322081 N ω
  set c := ∑ v ∈ N, (ω v * (1 / 2) + β v) with hc
  obtain ⟨w107008, w450578, w245214, w813937⟩ := w551565.w482449 B hγ hy s u
  obtain ⟨t, ht⟩ := w551565.v559849 hγ u
  obtain ⟨w185478, w431962, -, -⟩ := w551565.w482449 B hγ hy s t
  have w780414 : w530770 Y (w803705 B γ u) = 0 := w551565.w069370 B hγ ht w107008 w450578 w185478 w431962
  obtain ⟨w833823, w345467⟩ := w551565.w218133 B hγ u
  have w450868 : w903466.w478944 (V B γ) (V' B γ) (δ • w803705 B γ u ⊞₂ Y) :=
    w551565.w882519 hV (w551565.w794968 (w770024 B hγ hγ u).1 _) (w941638 N s hV fun v w573381 => v010796.w770024 hγ (hy v w573381))
  have hWV : w530770 (δ • w803705 B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := w828581 (V B γ) (δ • w803705 B γ u) Y
    have h2 := w828581 (V' B γ) (δ • w803705 B γ u) Y
    rw [w044525 (V B γ) (δ • w803705 B γ u), w044525 (V B γ) Y, w044525 (V B γ) (_ ⊞₂ _), w126598, w833823, w245214] at h1
    rw [w044525 (V' B γ) (δ • w803705 B γ u), w044525 (V' B γ) Y, w044525 (V' B γ) (_ ⊞₂ _), w126598, w345467, w813937] at h2
    unfold w903466.w478944 at w450868
    linarith
  have w713276 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have w528567 : w225675 (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(w893107 B hγ w713276).1, w909958, ← w206583, ← w206583, w133424 B hγ hγ, w133424 B hγ hγ,
      w133424 B hγ hγ, if_pos rfl, if_pos rfl, if_neg w713276]
    ring
  have w257914 : w225675 (w803705 B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x => w225675 x ^ 2) (w354287 B hγ u).1
    rw [w909958, w889675, w659468, w833823, ← w206583 (w714229.v957874 B γ u), w133424 B hγ hγ,
      if_pos rfl] at h
    rw [mul_pow, w528567] at h
    push_cast at h
    linarith
  rw [w909958, w909958, w889675, w889675, w659468, hWV, w126598, w044525 (w803705 B γ u) Y, w780414,
    mul_pow, mul_pow, w528567, w257914, hc]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem w093637 {ι : Type} (γ : ι → ℝ → ℝ≥0) (hγ : ∀ i, w485894 p (γ i)) (a : ι → ℝ≥0) (S : Finset ι) :
    w485894 p (∑ i ∈ S, a i • γ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact w485894.const 0
  | insert i S _ ih =>
    rw [Finset.sum_insert ‹_›]
    exact ((hγ i).smul (a i)).add ih

theorem w001277 {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, hdisj i j hij μ, mul_zero]

theorem w912828 : V B 0 = 0 := by
  have w254759 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h0 : w485894 p (0 : ℝ → ℝ≥0) := w485894.const 0
  rw [(w893107 B h0 w254759).1]
  have hz : ∀ t, B.F 0 (w924615 t) = 0 := fun t => w505569 B h0 (w888454 t) (fun _ _ => rfl)
  show B.F 0 (w924615 _) ⊞₂ B.F 0 (w924615 _) = 0
  rw [hz, hz, w360789]

theorem w018062 (N : Finset (OnePoint (ZMod p))) (μ : ℝ) :
    w441391 N (fun _ => (0 : ℝ → ℝ≥0)) (fun _ => 0) μ = 0 := by
  simp [w441391, w689512]

theorem w457564 {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, w485894 p γ → v010796 B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, w485894 p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    w225675 (v812354 p N (fun v => (v957874 B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, w441391 N (fun v => ∑ i ∈ S, a v i • γ i) (fun v => ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        w225675 (v812354 p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (v957874 B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := by
      intro v _
      show (B.F 0 (w924615 v) ⊞₂ V B 0) ⊞₂ y v = y v
      have h0 : w485894 p (0 : ℝ → ℝ≥0) := w485894.const 0
      rw [w505569 B h0 (w888454 v) (fun _ _ => rfl), w912828, w360789, w661912,
        w360789]
    rw [w996528 N s e]
    simp only [w018062, integral_zero, zero_add]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have w873088 : ∀ v, w485894 p (∑ j ∈ S, a v j • γ j) := fun v => w093637 γ hγ (a v) S
    have w773264 : ∀ v, w485894 p (∑ j ∈ S, b v j • γ j) := fun v => w093637 γ hγ (b v) S
    have e1 : v812354 p N (fun v => (v957874 B (a v i • γ i + ∑ j ∈ S, a v j • γ j) v ⊞₂
        V B (b v i • γ i + ∑ j ∈ S, b v j • γ j)) ⊞₂ y v) s =
        v812354 p N (fun v => (a v i • v957874 B (γ i) v ⊞₂ b v i • V B (γ i)) ⊞₂
          ((v957874 B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v)) s :=
      w996528 N s fun v w573381 => w154686 B (hγ i) (hγ i) (w873088 v) (w773264 v) _ _ (hy v w573381) v
    have hy' : ∀ v ∈ N, v010796 B (γ i) ((v957874 B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v) :=
      fun v w573381 => w286400 B (hγ i) (w873088 v) (w773264 v) (w001277 γ hdisj (a v) hi)
        (w001277 γ hdisj (b v) hi) (hy v w573381) v
    have h2 := w128207 B (hγ i) (hI i) N (fun v => a v i) (fun v => b v i) hy' s
    beta_reduce at h2
    rw [e1, h2, ih]
    have w694113 : ∫ μ, w441391 N (fun v => a v i • γ i + ∑ j ∈ S, a v j • γ j)
        (fun v => b v i • γ i + ∑ j ∈ S, b v j • γ j) μ ∂B.m =
        (2 * ((∑ v ∈ N, (a v i : ℝ)) / 2 + ∑ v ∈ N, (b v i : ℝ)) ^ 2 + (w322081 N (fun v => a v i) : ℝ) ^ 2 / 2) *
          ∫ μ, (γ i μ * γ i μ : ℝ) ∂B.m +
        ∫ μ, w441391 N (fun v => ∑ j ∈ S, a v j • γ j) (fun v => ∑ j ∈ S, b v j • γ j) μ ∂B.m := by
      rw [← integral_const_mul, ← integral_add ((v154376 (hγ i) (hγ i) B.w122488).const_mul _)
        (w622617 B N w873088 w773264)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun μ =>
        w484639 N (hI i) (fun v => a v i) (fun v => b v i) _ _
          (fun v μ => w001277 γ hdisj (a v) hi μ) (fun v μ => w001277 γ hdisj (b v) hi μ) μ)
    rw [w694113]
    ring

end w883580.Cone.w551565
