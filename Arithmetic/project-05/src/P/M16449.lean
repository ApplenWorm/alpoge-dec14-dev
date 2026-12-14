module

public import P.M59858
import P.M70859

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
theorem w260479 (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w453644) z (α γ : σ) w (𝔭 : v921748), α ≠ γ →
    R.v490046 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.v364617 R →
    w004246 (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ w982633, R.v322820 (𝔭.v489398 (Z α) (Z γ)) w982633) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (w225675 (S.K Z w) ^ 2 - (v296260 R.n S.κ (fun j => w (α, j)) - v296260 R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.v319415.w427330 𝔭 x (S.v319415.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 w713276 w512847 hz w233979 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, w913560.w508728.eventually_ge_atTop 1] with i hi w513829
    linarith [Real.log_nonneg w513829]
  set m := v296260 R.n S.κ (fun j => w (α, j)) - v296260 R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.v311397 a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.w477780 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * w225675 (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, w305471, w011199⟩ := w693700.v791119 (S := S) hn w713276 w512847 hz' w233979 hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) w011199⟩

private theorem w658394 {x y z : S.A.M.F} (hx : ∃ ρ, w904492.w327685 x ρ) (hy : ∃ ρ, w904492.w327685 y ρ)
    (hz : ∃ ρ, w904492.w327685 z ρ) (v : Fin 3) : ∃ ρ, w904492.w327685 (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem v208099.w501155 {x : S.w769829} {y} (h : S.v208099 y x) (i : ℕ) : ∃ ρ, w904492.w327685 (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem w140518 {x y z u v w : S.w769829} {x' y' z' u' v' w'} (hx : S.v208099 x' x) (hy : S.v208099 y' y)
    (hz : S.v208099 z' z) (hu : S.v208099 u' u) (w573381 : S.v208099 v' v) (hw : S.v208099 w' w) (i : ℕ) :
    w903466.w225675 (S.w881442 (x' i) (y' i) (z' i)) / S.lam i - w903466.w225675 (S.w881442 (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    w903466.w225675 (S.w881442 (x' i) (y' i) (z' i)) / S.lam i ≤
      w903466.w225675 (x' i) / S.lam i + w903466.w225675 (y' i) / S.lam i + w903466.w225675 (z' i) / S.lam i := by
  have w994276 := w621401 S.A.mass w692289 (S.w658394 (v208099.w501155 S hx i) (v208099.w501155 S hy i) (v208099.w501155 S hz i))
    (S.w658394 (v208099.w501155 S hu i) (v208099.w501155 S w573381 i) (v208099.w501155 S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at w994276
  have w881442 := dist_triangle (S.w881442 (x' i) (y' i) (z' i)) (S.w881442 (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 w881442).trans w994276.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right w994276.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem w388518 {x y z : S.w769829} {x' y' z'} (hx : S.v208099 x' x) (hy : S.v208099 y' y) (hz : S.v208099 z' z) :
    Tendsto (fun i => w903466.w225675 (S.w881442 (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (w973788 R.U fun i => w903466.w225675 (S.w881442 (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((v208099.w795797 hx).1.add (v208099.w795797 hy).1).add (v208099.w795797 hz).1
  refine w329950 R.U (C := w903466.w225675 x + w903466.w225675 y + w903466.w225675 z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (w903466.w603083 _) (Nat.cast_nonneg _))]
  exact (w140518 hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem w847068 {x y z u v w : S.w769829} {x' y' z' u' v' w'} (hx : S.v208099 x' x) (hy : S.v208099 y' y)
    (hz : S.v208099 z' z) (hu : S.v208099 u' u) (w573381 : S.v208099 v' v) (hw : S.v208099 w' w) :
    (w973788 R.U fun i => w903466.w225675 (S.w881442 (x' i) (y' i) (z' i)) / S.lam i) -
      (w973788 R.U fun i => w903466.w225675 (S.w881442 (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((w388518 hx hy hz).sub (w388518 hu w573381 hw))
    (((v208099.w844922 hx hu).add (v208099.w844922 hy w573381)).add (v208099.w844922 hz hw))
    fun i => (w140518 hx hy hz hu w573381 hw i).1

theorem w707216 {x y z : S.X} {x' y' z'} (hx : S.v208099 x' x.1) (hy : S.v208099 y' y.1) (hz : S.v208099 z' z.1) :
    Tendsto (fun i => w903466.w225675 (S.w881442 (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.w744042 x y z)) := by
  have le := w847068 hx hy hz (S.w851747 x) (S.w851747 y) (S.w851747 z)
  have ge := w847068 (S.w851747 x) (S.w851747 y) (S.w851747 z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [w744042, le_antisymm ge le]
  exact w388518 hx hy hz
theorem w813241 (x y z x' y' z' : S.X) : S.w744042 x y z - S.w744042 x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  w847068 (S.w851747 x) (S.w851747 y) (S.w851747 z) (S.w851747 x') (S.w851747 y') (S.w851747 z')
end v232698

end w357961.w075803
