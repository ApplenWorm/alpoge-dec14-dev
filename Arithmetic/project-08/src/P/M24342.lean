module

public import P.M53224
public import P.M93897

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w708254

open w678855

variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → w453644} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem w679757 (w512847 : w889322 R Z) (hF : w889322 R F) (w : σ × Fin R.n → ℝ≥0) : w225675 (W.K F w) = w225675 (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w593988.w803044, w593988.w803044, W.tow678855.w152492 w512847, W.tow678855.w152492 hF]

omit [DecidableEq σ] in
theorem w894608 (hn : 0 < R.n) (hF : ∀ δ, R.v322820 (F δ) (f δ)) (hi : R.w212643 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.v115716 (f δ)) (hu : R.w265173 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * v296260 R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.tow678855.w020316 * dist x (W.K F w) ≤ W.D x := by
  have w002935 : w889322 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.w241125 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have w994276 := w593988.w735373 (W.tow678855.ζ 1 (F δ)) (W.K F w) x
  rw [W.tow678855.w818913 (hF δ), NNReal.coe_one, one_mul, w593988.w044525, W.tow678855.w739833 w002935,
    w593988.w044525, dist_comm] at w994276
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem v606587 {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ w982633, R.v322820 (𝔭.v489398 (Z α) (Z γ)) w982633)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w = s) (hn : w225675 s = w225675 (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (v296260 R.n W.κ (fun j => w (α, j)) - v296260 R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.tow678855.w221981 h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := w225675 (W.K Z w) with hN
  have w595136 : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, w305471, w464261⟩ := W.w260479 Z z α γ w 𝔭 w713276 w512847 hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have w018422 : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at w305471
  have w994276 := W.tow678855.w581154 h x s (W.ν 𝔭 (W.K Z w))
  rw [W.w791263 𝔭 _ h, ← hN] at w994276
  have w698679 := mul_le_mul_of_nonneg_left (w994276.trans (mul_le_mul_of_nonneg_right w305471 w595136)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left w305471 hC]

theorem w439267 (hn : 0 < R.n) {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (w512847 : R.v490046 Z z)
    (w713276 : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (w240261 : R.v115716 (z α) = R.v115716 (z γ)) (hdt : 𝔭.depth R ≤ R.v115716 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) {w982633 : ℕ → ℝ} (hL : R.v322820 (𝔭.v489398 (Z α) (Z γ)) w982633)
    (w811480 : R.v115716 w982633 = R.v115716 (z γ) + 𝔭.depth R) {Y : w453644} {y : ℕ → ℝ} (hY : R.v322820 Y y) (hy : R.v115716 y = R.v115716 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.v489398 (Z α) (Z γ))) (hi : R.w212643 F)
    (hu : R.w265173 F (Function.update (Function.update (fun δ => R.v115716 (z δ)) γ (R.v115716 (z γ) - 𝔭.depth R)) α
      (R.v115716 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.v115716 (z δ)) γ (R.v115716 (z γ) - 𝔭.depth R)) α
    (R.v115716 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α w982633
  have data : ∀ δ, R.v322820 (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.v115716 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, w811480.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne w713276.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨w512847.w905906 δ, (w512847.2.1 δ).w748896.1, le_rfl⟩
  have w002935 : w889322 R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.tow678855.w020316 :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine v606587 W h hd w512847 w713276 hz hw ⟨_, hL⟩ hK (w679757 W (w889322.w845256 w512847) w002935 w) hC fun x => ?_
  have low := w894608 W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, w796348 w713276 (fun δ => R.v115716 (z δ)) _ _ w240261, ← W.w553336 hn w512847, ← ht] at low

end w357961.w075803.w708254
