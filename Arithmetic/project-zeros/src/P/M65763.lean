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

variable {p}

private theorem w742057 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 :=
  ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => h ε hε)

theorem w648293.w425068 {L : OnePoint K → w559729 M} {Y : Set (w559729 M)} (h : ∀ ε > 0, v090508 p L Y ε) : w648293 p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (w742057 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' hs => abs_nonpos_iff.1 (w742057 fun ε hε => (h ε hε).par y hy s s' hs)⟩

theorem w648293.approx {L L' : OnePoint K → w559729 M} {Y : Set (w559729 M)} {ε : ℝ} (h : w648293 p L' Y)
    (w305471 : ∀ s, dist (L' (v343061 p s)) (L (v343061 p s)) ≤ ε) : v090508 p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (v343061 p t) ⊞₂ z) (a • L (v343061 p t) ⊞₂ z) ≤ a * ε := by
    refine (w903466.w933315 _ z _ z).trans ?_
    rw [dist_self, add_zero, w903466.v039638]
    gcongr
    exact w305471 t
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · rw [add_mul]
    refine (dist_triangle_left _ _ (w926984 p (C.map (v343061 p)) (fun v => w v • L' v ⊞₂ y v) (v343061 p s))).trans
      (add_le_add ((w228926 p _ _ _ _).trans ?_) ?_)
    · rw [Finset.sum_map, Finset.sum_mul]
      gcongr with v w573381
      simpa [hw v w573381] using step _ _ v
    · rw [h.fibre C y hy ω w hw s]
      exact step _ _ _
  · have a t : |w530770 y (L' (v343061 p t)) - w530770 y (L (v343061 p t))| ≤ w225675 y * ε :=
      (w366186 _ _ _).trans (mul_le_mul_of_nonneg_left (w305471 t) (w603083 y))
    have e : _ + _ = (0 : ℝ) := h.par y hy s s' hs
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (a s), abs_le.1 (a s')]

theorem v090508.w212012 {M' : w322504.{0} K} {φ : M.tov747052.Hom M'.tov747052}
    {hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A} {L : OnePoint K → w559729 M} {Y : Set (w559729 M)}
    {ε : ℝ} (h : v090508 p (fun v => w322504.w842033 φ hφ (L v)) (w322504.w842033 φ hφ '' Y) ε) : v090508 p L Y ε := by
  have iso := w322504.w483992 φ hφ
  have hn y : w225675 (w322504.w842033 φ hφ y) = w225675 y := by
    simpa [w225675, w322504.w608777] using iso.dist_eq y 0
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · simpa only [← w322504.w919229, ← w322504.w127528, w761758, iso.dist_eq] using
      h.fibre C (fun v => w322504.w842033 φ hφ (y v)) (fun v w573381 => ⟨_, hy v w573381, rfl⟩) ω w hw s
  · simpa only [w322504.w948989, hn] using h.par _ ⟨y, hy, rfl⟩ s s' hs

theorem w648293.mono {L : OnePoint K → w559729 M} {Y Y' : Set (w559729 M)} (h : w648293 p L Y) (le : Y' ⊆ Y) : w648293 p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v w573381 => le (hy v w573381), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem w356510 (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    w322081 C (fun v => p ^ j * ω v) = p ^ j * w322081 C ω ∧
      (0 < w322081 C ω → w827764 C (fun v => p ^ j * ω v) = w827764 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := w605177 (p := p) C fun v => (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos => ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

theorem w648293.v327982 {L : OnePoint K → w559729 M} {Y : Set (w559729 M)} (h : w648293 p L Y) (j : ℕ) :
    w648293 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => (h.par y hy s s' hs).v391426 c⟩
  obtain ⟨d, f⟩ := w356510 (p := p) C (fun v => c * ω v) j
  rw [show (fun v => (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v => mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v => c * ω v) (fun v => w v * c) (fun v w573381 => by rw [hw v w573381, mul_comm]) s]
  rcases eq_zero_or_pos (w322081 C fun v => c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end w357961.w080701.w280853
