module

public import P.M21139
public import P.M81603
public import P.M61607
public import P.M27881
public import P.M65867
public import P.M99878
public import P.M70436
public import P.M13756
public import P.M75375

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

namespace w661221

private theorem w245688 (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem w229616 {L : Type} [w694147 L] {y : w560912 L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : w560912 L, x.v008408 = G ∧ w623087 x y δ) : y.v008408 = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine w560912.w556583 y fun a => le_antisymm ?_ ?_
  · rw [← w560912.w212221]
    refine ge_of_tendsto' (w245688 y.v008408 a) fun k => ?_
    obtain ⟨x, hx, w305471⟩ := h _ (pos k)
    rw [← hx, w560912.w212221, w560912.w212221]
    exact w560912.w472769 (w305471.1 a)
  · refine ge_of_tendsto' (w245688 G a) fun k => ?_
    obtain ⟨x, hx, w305471⟩ := h _ (pos k)
    rw [← hx, w560912.w212221]
    exact w560912.w472769 (w305471.2 a)

private theorem w826411 {L : Type} [w694147 L] {y : w560912 L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : w560912 L, w225675 x = s ∧ w623087 x y δ) : w225675 y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(v296260 L) + 1 := by positivity
  obtain ⟨x, hx, w305471⟩ := h (ε / (√(v296260 L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(v296260 L) + 1) * √(v296260 L) :=
    w560912.w363269 (div_pos hε root).le (fun a => w305471.1 a) fun a => w305471.2 a
  have small : ε / (√(v296260 L) + 1) * √(v296260 L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (v296260 L)]
  rw [Real.dist_eq, ← hx, w903466.w225675, w903466.w225675]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem w980481 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    w012146 (1 : Matrix σ σ (v608917 p)) := by
  have w581994 : (fun α l => ((1 : Matrix σ σ (v608917 p)) α l).coeff 0) = fun α => Pi.basisFun (w080701.w702044 p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold w012146
  rw [w581994]
  exact (Pi.basisFun (w080701.w702044 p) σ).linearIndependent

end w661221

open w661221 in
theorem w779101 : w661221 := by
  intro _ p _ _ W n ζ ξ κ _ _ hex w693142 w592256 A σ _ _ _ Z w a w512847 hw
  classical
  obtain ⟨E, hE, w752278⟩ := w592256 (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) w512847 hw
    fun _ => w980481
  have base := w693142.base E a hE
  have w305471 : ∀ δ > 0, ∃ x : W.M.F, (x.v008408 = (ζ E a).v008408 ∧ w225675 x = w225675 (ζ E a)) ∧ w623087 x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := w752278 δ hδ
    refine ⟨w169362 hΦ (ζ E a), ⟨w322504.w186187 _ _ _, w560388.w134785 _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold w560388.v645707 at hn ⊢
  rw [w229616 fun δ hδ => (w305471 δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    w826411 fun δ hδ => (w305471 δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
