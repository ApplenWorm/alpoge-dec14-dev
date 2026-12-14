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
      𝔭.depth R * (w225675 (S.K Z w) ^ 2 - (v296260 R.n S.κ (fun j => w (α, j)) -
          v296260 R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.v319415.w427330 𝔭 x (S.v319415.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 w713276 w512847 hz w233979 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, w913560.w508728.eventually_ge_atTop 1] with i hi w513829
    linarith [Real.log_nonneg w513829]
  have e2 : (0 : ℝ) < ε / 2 := half_pos hε
  have inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : Tendsto (fun k : ℕ => √(2 * (v296260 R.n S.κ (fun j => w (α, j)) -
      v296260 R.n S.κ fun j => w (γ, j))
      / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (2 * (v296260 R.n S.κ (fun j => w (α, j)) -
      v296260 R.n S.κ fun j => w (γ, j)))).sqrt
  have w293545 : Tendsto (fun k : ℕ => 𝔭.depth R * ((v296260 R.n S.κ (fun j => w (α, j)) -
      v296260 R.n S.κ fun j => w (γ, j)) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (v296260 R.n S.κ (fun j => w (α, j)) -
      v296260 R.n S.κ fun j => w (γ, j))).const_mul (𝔭.depth R)
  obtain ⟨k, hk₁, hk₂⟩ := ((sq.eventually (gt_mem_nhds e2)).and (w293545.eventually (gt_mem_nhds
      e2))).exists
  have w344057 : Tendsto (fun a => dist (S.K Z w) (S.v311397 a (S.K Z w))) atTop (𝓝 0) := by
    simpa [dist_comm] using (S.w477780 (S.K Z w)).dist (tendsto_const_nhds (x := S.K Z w))
  have tl' : Tendsto (fun a => 𝔭.depth R * (((k : ℝ) + 3) * dist (S.K Z w) (S.v311397 a (S.K Z w)) *
      w225675 (S.K Z w))) atTop (𝓝 0) := by
    simpa using ((w344057.const_mul ((k : ℝ) + 3)).mul_const (w225675 (S.K Z w))).const_mul (𝔭.depth R)
  obtain ⟨a, ha₁, ha₂⟩ := ((w344057.eventually (gt_mem_nhds e2)).and (tl'.eventually (gt_mem_nhds
      e2))).exists
  obtain ⟨x, hx, hb⟩ := w693700.v791119 (S := S) hn w713276 w512847 hz' w233979 hw hL k a
  refine ⟨x, by linarith, ?_⟩
  show _ ≤ 𝔭.depth R * (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν (S.K Z w))
  nlinarith [hb, hk₂, ha₂]

private theorem w068712 {x : S.w769829} {y : ℕ → S.A.M.F} (h : S.v208099 y x) (i : ℕ) : ∃ ρ,
    w904492.w327685 (y i) ρ :=
  let ⟨ρ, hρ, _⟩ := h.1.range
  ⟨ρ i, hρ i⟩

private theorem w502361 {a b c a' b' c' : S.A.M.F} (ha : ∃ ρ, w904492.w327685 a ρ) (hb : ∃ ρ,
    w904492.w327685 b ρ)
    (hc : ∃ ρ, w904492.w327685 c ρ) (ha' : ∃ ρ, w904492.w327685 a' ρ) (hb' : ∃ ρ, w904492.w327685 b' ρ)
    (hc' : ∃ ρ, w904492.w327685 c' ρ) {l : ℝ} (hl : 0 ≤ l) :
    w903466.w225675 (S.w881442 a b c) / l - w903466.w225675 (S.w881442 a' b' c') / l ≤ dist a a' / l + dist b b' / l +
        dist c c' / l ∧
    w903466.w225675 (S.w881442 a b c) / l ≤ w903466.w225675 a / l + w903466.w225675 b / l + w903466.w225675 c / l := by
  have w315711 : ∀ {u v t : S.A.M.F}, (∃ ρ, w904492.w327685 u ρ) → (∃ ρ, w904492.w327685 v ρ) → (∃ ρ,
      w904492.w327685 t ρ) →
      ∀ e : Fin 3, ∃ ρ, w904492.w327685 (![u, v, t] e) ρ := fun hu w573381 ht e => by
    fin_cases e
    exacts [hu, w573381, ht]
  have s0 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  obtain ⟨h₁, h₂⟩ := w621401 S.A.mass w692289 (w315711 ha hb hc) (w315711 ha' hb' hc') s0
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h₁ h₂
  rw [← sub_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ hl, div_le_div_of_nonneg_right h₂ hl⟩
  have w881442 := dist_triangle (v754111 S.A.mass (w447294 ℚ) ![a, b, c] (0, 1)) (v754111 S.A.mass (w447294 ℚ) ![a', b',
      c'] (0, 1)) 0
  simp only [w903466.w225675, v232698.w881442]
  linarith

theorem w707216 {x y z : S.X} {x' y' z'} (hx : S.v208099 x' x.1) (hy : S.v208099 y' y.1) (hz : S.v208099 z'
    z.1) :
    Tendsto (fun i => w903466.w225675 (S.w881442 (x' i) (y' i) (z' i)) /
        S.lam i) (R.U : Filter ℕ) (𝓝 (S.w744042 x y z)) := by
  set f := fun i => w903466.w225675 (S.w881442 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
  have w146188 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have w797567 := fun (u : S.X) i => S.w068712 (S.w851747 u) i
  have w641148 : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ (w903466.w225675 x.1 + 1) + (w903466.w225675 y.1 + 1) +
      (w903466.w225675 z.1 + 1) := by
    filter_upwards [(v208099.w795797 (S.w851747 x)).1.eventually_le_const (lt_add_one _),
      (v208099.w795797 (S.w851747 y)).1.eventually_le_const (lt_add_one _),
      (v208099.w795797 (S.w851747 z)).1.eventually_le_const (lt_add_one _)] with i h₁ h₂ h₃
    rw [abs_of_nonneg (div_nonneg (w603083 _) (w146188 i))]
    have := (S.w502361 (w797567 x i) (w797567 y i) (w797567 z i) (w797567 x i) (w797567 y i) (w797567 z i) (w146188 i)).2
    linarith
  have lim : Tendsto f (R.U : Filter ℕ) (𝓝 (S.w744042 x y z)) := w329950 R.U w641148
  have w938749 : Tendsto (fun i => dist (x' i) (S.rep x i) / S.lam i + dist (y' i) (S.rep y i) /
      S.lam i +
      dist (z' i) (S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using ((v208099.w844922 hx (S.w851747 x)).add (v208099.w844922 hy (S.w851747 y))).add
      (v208099.w844922 hz (S.w851747 z))
  have w305471 : Tendsto (fun i => w903466.w225675 (S.w881442 (x' i) (y' i) (z' i)) / S.lam i -
      f i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) w938749
    have up := (S.w502361 (S.w068712 hx i) (S.w068712 hy i) (S.w068712 hz i) (w797567 x i) (w797567 y
        i) (w797567 z i)
      (w146188 i)).1
    have down := (S.w502361 (w797567 x i) (w797567 y i) (w797567 z i) (S.w068712 hx i) (S.w068712 hy i)
        (S.w068712 hz i)
      (w146188 i)).1
    rw [dist_comm (S.rep x i), dist_comm (S.rep y i), dist_comm (S.rep z i)] at down
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨up, by linarith⟩
  simpa using w305471.add lim
theorem w813241 (x y z x' y' z' : S.X) : S.w744042 x y z - S.w744042 x' y' z' ≤ dist x x' + dist y y' +
    dist z z' := by
  have w146188 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have w797567 := fun (u : S.X) i => S.w068712 (S.w851747 u) i
  have w938749 := ((v208099.w844922 (S.w851747 x) (S.w851747 x')).add (v208099.w844922 (S.w851747 y)
    (S.w851747 y'))).add (v208099.w844922 (S.w851747 z) (S.w851747 z'))
  exact le_of_tendsto_of_tendsto' ((S.w707216 (S.w851747 x) (S.w851747 y) (S.w851747 z)).sub
    (S.w707216 (S.w851747 x') (S.w851747 y') (S.w851747 z'))) w938749 fun i =>
    (S.w502361 (w797567 x i) (w797567 y i) (w797567 z i) (w797567 x' i) (w797567 y' i) (w797567 z' i) (w146188 i)).1
end v232698

end w357961.w075803
