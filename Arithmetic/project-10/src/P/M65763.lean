module

public import P.M90152

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w280853
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure w648293 (L : OnePoint K → w559729 M) (Y : Set (w559729 M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → w559729 M), (∀ v ∈ C, y (v343061 p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (v343061 p v) = ω v) → ∀ s,
      w926984 p (C.map (v343061 p)) (fun v => w v • L v ⊞₂ y v) (v343061 p s) =
        w322081 C ω • L (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → w478944 (L (v343061 p s)) (L (v343061 p s')) y

structure v090508 (L : OnePoint K → w559729 M) (Y : Set (w559729 M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → w559729 M), (∀ v ∈ C, y (v343061 p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (v343061 p v) = ω v) → ∀ s,
      dist (w926984 p (C.map (v343061 p)) (fun v => w v • L v ⊞₂ y v) (v343061 p s))
        (w322081 C ω • L (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + w322081 C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |w530770 y (L (v343061 p s)) + w530770 y (L (v343061 p s'))| ≤ 2 * w225675 y * ε

private theorem w742057 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem w648293.w425068 {L : OnePoint K → w559729 M} {Y : Set (w559729 M)} (h : ∀ ε > 0, v090508 p L Y ε) : w648293 p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (w742057 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (w742057 fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem w648293.approx {L L' : OnePoint K → w559729 M} {Y : Set (w559729 M)} {ε : ℝ} (h : w648293 p L' Y)
    (w305471 : ∀ s, dist (L' (v343061 p s)) (L (v343061 p s)) ≤ ε) : v090508 p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (v343061 p v) ⊞₂ z) (a • L (v343061 p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (w933315 _ _ _ _).trans (by rw [dist_self, add_zero, w903466.v039638]; gcongr; exact w305471 v)
    have w994276 := w228926 p (C.map (v343061 p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (v343061 p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at w994276
    refine (dist_triangle_left _ _ _).trans (add_le_add (w994276.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v w573381 => hw v w573381 ▸ box _ _ _
  par y hy s s' ne := by
    have w994276 : ∀ v, |w530770 y (L' (v343061 p v)) - w530770 y (L (v343061 p v))| ≤ w225675 y * ε := fun v =>
      (w366186 _ _ _).trans (mul_le_mul_of_nonneg_left (w305471 v) (w603083 y))
    have zero : w530770 y (L' (v343061 p s)) + w530770 y (L' (v343061 p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (w994276 s), abs_le.1 (w994276 s')]

theorem v090508.w212012 {M' : w322504.{0} K} {φ : M.tov747052.Hom M'.tov747052}
    {hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A} {L : OnePoint K → w559729 M} {Y : Set (w559729 M)}
    {ε : ℝ} (h : v090508 p (fun v => w322504.w842033 φ hφ (L v)) (w322504.w842033 φ hφ '' Y) ε) : v090508 p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (w322504.w483992 φ hφ).dist_eq]
    simp only [← w761758, w322504.w127528, w322504.w919229]
    exact h.fibre C _ (fun v w573381 => ⟨_, hy v w573381, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [w322504.w948989, w322504.w948989, w225675, ← w322504.w608777 φ hφ, (w322504.w483992 φ hφ).dist_eq] at this

theorem w648293.mono {L : OnePoint K → w559729 M} {Y Y' : Set (w559729 M)} (h : w648293 p L Y) (le : Y' ⊆ Y) : w648293 p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v w573381 => le (hy v w573381), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem w356510 (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    w322081 C (fun v => p ^ j * ω v) = p ^ j * w322081 C ω ∧
      (0 < w322081 C ω → w827764 C (fun v => p ^ j * ω v) = w827764 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨w938749, line⟩ := w605177 C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [w938749, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem w648293.v327982 {L : OnePoint K → w559729 M} {Y : Set (w559729 M)} (h : w648293 p L Y) (j : ℕ) :
    w648293 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨w938749, line⟩ := w356510 C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at w938749 line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v w573381 => by rw [hw v w573381]) s, w938749, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (w322081 C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, w903466.v720974, w903466.v720974]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).v391426 _
end w357961.w080701.w280853
