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
  filter_upwards [h, hu, w913560.w508728.eventually_ge_atTop 1] with i hi hu w513829
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ w513829 two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem w551207.w254352 {w w' : ℕ → ℝ} (h : w551207 R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have w513829 := w913560.w508728 (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := w513829.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.w654594 one, w513829] with i hi w513829
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem w551207.w905906 (h : w551207 R (z α) (z γ)) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) : R.v322820 (Z α + w220534 P • Z γ) (z α) := by
  refine w512847.w987027 w713276 (h.w654594 ?_)
  filter_upwards [hP, w913560.w508728.eventually_ge_atTop 1] with i hi w513829
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.w164950 hi w513829).2.2.2

def v670591 (S : v232698 R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.v311397 a z₀) + √(2 * m / k)

theorem w165876 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => v670591 S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.w477780 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [v670591, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

theorem w948441 (hn : 0 < R.n) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) (w938749 : w551207 R (z α) (z γ))
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.w597018 fun P =>
    w225675 (S.K Z w) ^ 2 - 6 * v670591 S (S.K Z w) (v296260 R.n S.κ (fun j => w (α, j)) - v296260 R.n S.κ fun j => w (γ, j)) k a *
      w225675 (S.K Z w) ≤
    S.v319415.w427330 (.fin P) (S.K (Function.update Z α (Z α + w220534 P • Z γ)) w) (S.v319415.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.w466472 w512847 w713276 w938749.w254352 w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, w734719⟩ := S.w467366 hn F w512847 w713276 pos inj hw 0 1 (w913560.w058786 0)
    (w913560.w058786 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using w512847.w905906 α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at w734719
  refine ((w852436 F hk neg hy₀ (e₀.mono fun _ => And.left)).v873474 w913560.w163475).mono
    fun P ⟨w161648, w247121⟩ => ?_
  have hP := w913560.w280348 w247121
  have size := w938749.w905906 w512847 w713276 w247121
  obtain ⟨x, y, hy, e, -, -, w305471⟩ := S.w467366 hn F w512847 w713276 pos inj hw (w220534 P) 1 hP.2.1 (w913560.w058786 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at w305471
  have w002935 := w678855.w889322.w845256 w512847
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.v319415.w237009 hP (S.v319415.w679757 w002935 (w002935.v795797 w713276 ⟨_, size⟩) w) ?_ w734719 w305471
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.w445673 a _) ?_
  · rw [w593988.w889675, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.v319415.w110835 _ _ _ _ hP, w593988.w889675, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (w161648 x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem w922498 (hn : 0 < R.n) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) (w938749 : w551207 R (z α) (z γ)) :
    R.w597018 fun P => S.v319415.w408019 (.fin P) (w220534 P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | w004246 (fun j => w (α, j)) fun j => w (γ, j)}
  have w979313 := w913560.w597018.v142819 count fun w hw => w913560.w597018.all fun j : ℕ =>
    w948441 (S := S) hn w512847 w713276 w938749 (sub hw) (Nat.le_add_left 2 j) j
  refine (w979313.v873474 w913560.w163475).mono fun P ⟨h, w247121⟩ => ?_
  have hP := w913560.w280348 w247121
  have size := w938749.w905906 w512847 w713276 w247121
  have w002935 := w678855.w889322.w845256 w512847
  refine S.v319415.w932703 hP w002935 w713276 ⟨_, size⟩ dense fun w hw => ?_
  refine S.v319415.w221981 hP (S.v319415.w679757 w002935 (w002935.v795797 w713276 ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((w165876 (S.K Z w) _).const_mul 6).mul_const (w225675 (S.K Z w))).const_sub (w225675 (S.K Z w) ^ 2)

end w275980
end w357961.w075803
