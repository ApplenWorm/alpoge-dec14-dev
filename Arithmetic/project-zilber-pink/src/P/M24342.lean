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
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w593988.w803044, w593988.w803044, W.tow678855.w152492 hF,
    W.tow678855.w152492 w512847]

omit [DecidableEq σ] in
theorem w894608 (hn : 0 < R.n) (hF : ∀ δ, R.v322820 (F δ) (f δ)) (hi : R.w212643 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.v115716 (f δ)) (hu : R.w265173 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * v296260 R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.tow678855.w020316 * dist x (W.K F w) ≤ W.D x := by
  have w887369 : w889322 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  have term : ∀ δ, t δ * v296260 R.n W.κ (fun j => w (δ, j)) -
      t δ * (√W.tow678855.w020316 * dist x (W.K F w)) ≤ t δ * w530770 x (W.tow678855.ζ 1 (F δ)) := by
    intro δ
    have hm := W.tow678855.w739833 w887369 w δ
    have hl := w593988.w735373 (W.tow678855.ζ 1 (F δ)) (W.K F w) x
    rw [W.tow678855.w818913 (hF δ) 1, NNReal.coe_one, one_mul, w593988.w044525 _ (W.K F w), hm,
      w593988.w044525, dist_comm] at hl
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
  have hsum := Finset.sum_le_sum fun δ (_ : δ ∈ Finset.univ) => term δ
  rw [Finset.sum_sub_distrib] at hsum
  have e : (∑ δ, t δ) * √W.tow678855.w020316 * dist x (W.K F w) =
      ∑ δ, t δ * (√W.tow678855.w020316 * dist x (W.K F w)) := by
    rw [mul_assoc, Finset.sum_mul]
  linarith [W.w241125 hn hF ht hu x]

theorem v606587 {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ w982633, R.v322820 (𝔭.v489398 (Z α) (Z γ)) w982633)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w = s) (hn : w225675 s = w225675 (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (v296260 R.n W.κ (fun j => w (α, j)) - v296260 R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  set N := w225675 (W.K Z w) with hN
  have w595136 : 0 ≤ N := dist_nonneg
  have w359384 : dist (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) = N := W.w791263 𝔭 _ h
  have key : ∀ η > 0, 𝔭.depth R * N ^ 2 ≤ 𝔭.depth R * W.w427330 𝔭 s (W.ν 𝔭 (W.K Z w)) + η := by
    intro η hη
    have hpos : 0 < 1 + C + 𝔭.depth R * N := by positivity
    set ε := η / (1 + C + 𝔭.depth R * N) with hε
    have hε0 : 0 < ε := div_pos hη hpos
    obtain ⟨x, hx, w424931⟩ := W.w260479 Z z α γ w 𝔭 w713276 w512847 hz h hw hL ε hε0
    rw [hs] at hx
    have hlip := W.w200129 𝔭 x s (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) h
    rw [W.w462505 𝔭 x h, W.w462505 𝔭 s h, w359384] at hlip
    have hlo := low x
    have c1 : C * dist x s ≤ C * ε := mul_le_mul_of_nonneg_left hx hC
    have c2 : 𝔭.depth R * (dist x s * N) ≤ 𝔭.depth R * (ε * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w595136) hd.le
    have w915672 : 𝔭.depth R * (W.w427330 𝔭 x (W.ν 𝔭 (W.K Z w)) - W.w427330 𝔭 s (W.ν 𝔭 (W.K Z w))) ≤
        𝔭.depth R * (dist x s * N) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    have he : ε * (1 + C + 𝔭.depth R * N) = η := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have hb : N ^ 2 ≤ W.w427330 𝔭 s (W.ν 𝔭 (W.K Z w)) :=
    le_of_mul_le_mul_left (le_of_forall_pos_le_add key) hd
  have hsq := W.w534185 𝔭 s (W.ν 𝔭 (W.K Z w)) h
  rw [w359384, hn] at hsq
  exact (dist_le_zero.mp (by nlinarith [dist_nonneg (x := W.ν 𝔭 (W.K Z w)) (y := W.ν 𝔭 s)])).symm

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
  set d := 𝔭.depth R
  set f := Function.update (Function.update z γ y) α w982633 with hf
  set t := Function.update (Function.update (fun δ => R.v115716 (z δ)) γ (R.v115716 (z γ) - d)) α (R.v115716 (z γ) + d)
    with htd
  have hFs : ∀ δ, R.v322820 (F δ) (f δ) := by
    intro δ
    rw [hF, hf]
    by_cases ha : δ = α
    · subst ha
      simpa only [Function.update_self] using hL
    by_cases hg : δ = γ
    · subst hg
      simpa only [Function.update_of_ne ha, Function.update_self] using hY
    simpa only [Function.update_of_ne ha, Function.update_of_ne hg] using w512847.w905906 δ
  have ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.v115716 (f δ) := by
    intro δ
    have h0 := (w512847.2.1 γ).w748896.1
    by_cases ha : δ = α
    · subst ha
      simp only [htd, hf, Function.update_self, w811480]
      constructor <;> linarith
    by_cases hg : δ = γ
    · subst hg
      simp only [htd, hf, Function.update_of_ne ha, Function.update_self, hy]
      constructor <;> linarith
    simp only [htd, hf, Function.update_of_ne ha, Function.update_of_ne hg]
    exact ⟨(w512847.2.1 δ).w748896.1, le_rfl⟩
  have w887369 : w889322 R F := ⟨fun δ => ⟨_, hFs δ⟩, hi⟩
  refine v606587 W h hd w512847 w713276 hz hw ⟨w982633, hL⟩ rfl ?_ (C := (∑ δ, t δ) * √W.tow678855.w020316)
    (mul_nonneg (Finset.sum_nonneg fun δ _ => (ht δ).1) (Real.sqrt_nonneg _)) fun x => ?_
  · rw [hK]
    exact w679757 W (w889322.w845256 w512847) w887369 w
  · have w752278 := w894608 W hn hFs hi ht hu w x
    have hsum := w796348 w713276 (fun δ => R.v115716 (z δ))
      (fun δ => v296260 R.n W.κ (fun j => w (δ, j))) d w240261
    rw [← htd] at hsum
    have w416683 := W.w553336 hn w512847 w
    rw [hK]
    linarith

end w357961.w075803.w708254
