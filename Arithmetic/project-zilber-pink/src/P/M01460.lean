module
public import P.M94539

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
namespace w275980
variable {R : w913560} {S : v232698 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def w551207 (R : w913560) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem w551207.w654594 {w w' : ℕ → ℝ} (h : w551207 R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, (R.w513829.mono_left R.hU).eventually_ge_atTop 1] with i hi hui w513829
  have e := Real.exp_pos (w' i)
  have p : (0 : ℝ) ≤ R.P₀ i := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hui (by linarith : (0 : ℝ) ≤ R.J i), mul_nonneg (mul_nonneg p e.le)
    (by nlinarith : (0 : ℝ) ≤ R.J i * (R.J i - 1))]

theorem w551207.w254352 {w w' : ℕ → ℝ} (h : w551207 R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  filter_upwards [h, (R.w513829.mono_left R.hU).eventually_ge_atTop 1] with i hi w513829
  have p : (1 : ℝ) ≤ R.P₀ i := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have e := Real.exp_pos (w' i)
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i) e.le]

omit [DecidableEq σ] in
theorem w551207.w905906 (h : w551207 R (z α) (z γ)) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) : R.v322820 (Z α + w220534 P • Z γ) (z α) := by
  refine w512847.w987027 w713276 ((h.w654594 (u := fun i => (P i : ℝ)) (hP.mono fun i hi => ?_)).mono fun i hi => by simpa)
  simp only [w913560.w247121, Finset.mem_filter, Finset.mem_Icc] at hi
  have : P i ≤ 2 * R.P₀ i := hi.1.2.trans (Nat.floor_le_of_le (by
    push_cast [w913560.P₀]; linarith [Nat.le_ceil (R.J i ^ 10)]))
  exact_mod_cast this

def v670591 (S : v232698 R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.v311397 a z₀) + √(2 * m / k)

theorem w165876 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => v670591 S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have clip := tendsto_iff_dist_tendsto_zero.1 ((S.w477780 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  simpa [v670591, dist_comm z₀, Function.comp_def] using clip.add root

theorem w948441 (hn : 0 < R.n) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) (w938749 : w551207 R (z α) (z γ))
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.w597018 fun P =>
    w225675 (S.K Z w) ^ 2 - 6 * v670591 S (S.K Z w) (v296260 R.n S.κ (fun j => w (α, j)) - v296260 R.n S.κ fun j => w (γ, j)) k a *
      w225675 (S.K Z w) ≤
    S.v319415.w427330 (.fin P) (S.K (Function.update Z α (Z α + w220534 P • Z γ)) w) (S.v319415.ν (.fin P) (S.K Z w)) := by
  have hN : Function.Injective fun v : Fin k => -((v : ℕ) + 1 : ℤ) := fun v v' e => Fin.ext (by simpa using e)
  have neg : ∀ v : Fin k, -((v : ℕ) + 1 : ℤ) < 0 := fun v => by omega
  obtain ⟨F⟩ := S.w466472 w512847 w713276 w938749.w254352 w hN a
  have w342103 : R.v860484 1 := ⟨0, .of_forall fun i => by simp⟩
  have w002935 := w678855.w889322.w845256 w512847
  have e0 : (1 : v998482) • Z α + (0 : v998482) • Z γ = Z α := by rw [one_smul, zero_smul, add_zero]
  obtain ⟨x₀, y₀, w370594, w163442, -, w267457, w734719⟩ := S.w467366 hn F w512847 w713276 (by omega) hN hw 0 1
    ⟨0, .of_forall fun i => by simp⟩ w342103
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    (by rw [e0]; exact ⟨_, w512847.w905906 α⟩)
  rw [e0, Function.update_eq_self] at w734719
  have con := w852436 F hk neg w370594 (w163442.mono fun i hi => hi.1)
  refine ((con.v873474 w913560.w163475).v873474 w913560.w650190).mono fun P ⟨⟨hc, w054873⟩, w112801⟩ => ?_
  have w188036 : (1 : v998482) • Z α + w220534 P • Z γ = Z α + w220534 P • Z γ := by rw [one_smul]
  obtain ⟨x, y, rep, fib, -, -, w305471⟩ := S.w467366 hn F w512847 w713276 (by omega) hN hw (w220534 P) 1 w112801.2.1 w342103
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by have := neg v; simp only [Pi.one_apply, mul_one, w220534]; omega⟩)
    (by rw [w188036]; exact ⟨_, w938749.w905906 w512847 w713276 w054873⟩)
  rw [w188036] at w305471
  have hx : w225675 ((k : ℝ≥0)⁻¹ • x₀) ≤ w225675 (S.K Z w) := by
    rw [w593988.w889675, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact w267457
  refine S.v319415.w237009 w112801 (S.v319415.w679757 w002935 (w002935.v795797 w713276 ⟨_, w938749.w905906 w512847 w713276 w054873⟩) w) hx w734719
    w305471 (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.w445673 a _) ?_
  have h := mul_le_mul_of_nonneg_left (hc x y rep (fib.mono fun i hi => hi.1)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) k))
  rw [S.v319415.w110835 _ _ _ _ w112801, w593988.w889675, NNReal.coe_inv, NNReal.coe_natCast]
  refine le_of_eq_of_le ?_ h
  ring

theorem w922498 (hn : 0 < R.n) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) (w938749 : w551207 R (z α) (z γ)) :
    R.w597018 fun P => S.v319415.w408019 (.fin P) (w220534 P) Z α γ := by
  obtain ⟨T, hTs, w236722, w344921⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {a : σ × Fin R.n → ℝ≥0 | w004246 (fun j => a (α, j)) fun j => a (γ, j)}).exists_countable_dense_subset
  have w038678 := w913560.w597018.v142819 w236722 fun a ha => w913560.w597018.all fun j : ℕ =>
    w948441 (S := S) (w := a) hn w512847 w713276 w938749 (hTs ha) (k := j + 2) (by omega) j
  refine ((w038678.v873474 w913560.w163475).v873474 w913560.w650190).mono fun P ⟨⟨hb, w054873⟩, w112801⟩ => ?_
  have w002935 := w678855.w889322.w845256 w512847
  have hs : ∃ y, R.v322820 (Z α + w220534 P • Z γ) y := ⟨_, w938749.w905906 w512847 w713276 w054873⟩
  refine S.v319415.w932703 w112801 w002935 w713276 hs w344921 fun a ha => ?_
  have lim := tendsto_const_nhds (x := w225675 (S.K Z a) ^ 2).sub
    (((w165876 (S := S) (S.K Z a)
      (v296260 R.n S.κ (fun j => a (α, j)) - v296260 R.n S.κ fun j => a (γ, j))).const_mul 6).mul_const (w225675 (S.K Z a)))
  rw [mul_zero, zero_mul, sub_zero] at lim
  have le := le_of_tendsto' lim fun j => hb a ha j
  have d := S.v319415.w534185 (.fin P) (S.K (Function.update Z α (Z α + w220534 P • Z γ)) a) (S.v319415.ν (.fin P) (S.K Z a)) w112801
  rw [S.v319415.w791263 _ _ w112801, S.v319415.w679757 w002935 (w002935.v795797 w713276 hs) a] at d
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end w275980
end w357961.w075803
