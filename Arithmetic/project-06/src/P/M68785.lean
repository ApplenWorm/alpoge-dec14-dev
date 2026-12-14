module

public import P.M83911
public import P.M70192
public import P.M17972

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace w357961.w080701.w711531
open w903466 w904492 v747052 w322504

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u} [w694147 N]
  (U : w694147.v821677 𝒰 L N) {x y z : ∀ i, w560912 (L i)} (hx : w560912.w307669 𝒰 x)
include hx

theorem w985535 (hy : w560912.w307669 𝒰 y) (h : ∀ i, w560912.w880964 (x i) (y i)) : w560912.w880964 (U.v054060 x) (U.v054060 y) := by
  rw [w560912.w880964, ← (U.w675445 hx hy).2, funext h]
  exact (U.v506958 0).2

theorem w772567 (hy : w560912.w307669 𝒰 y) (hz : w560912.w307669 𝒰 z) (o : ∀ i, w560912.w880964 (x i) (y i))
    (h : ∀ i, w560912.w746031 (x i) (y i) (z i)) : w560912.w746031 (U.v054060 x) (U.v054060 y) (U.v054060 z) := by
  have lim := (U.w826453 hz hx).add (U.w826453 hz hy)
  simp only [fun i => ((o i).w584887 (z i)).1 (h i)] at lim
  exact ((w985535 U hx hy o).w584887 _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem w024423 {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), v234420 (x i).v008408 g m)
    (a : ℝ) : (U.v054060 x).v008408 {a} ≤ m := by
  have up : (U.v054060 x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.w269943 hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.v054060 x).step (a - g / 2 + g) := by
    rw [U.w269943 hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.w466224 fun i => (x i).step (a - g / 2)).sub
    (U.w466224 fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← w077344 (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, w077344 _ (by linarith)]
  linarith [w560912.w472769 up, w560912.w472769 low]
end Ultra

variable {K : Type} [Field K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → w559729 M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, w456370 p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem w780646 (s : OnePoint K) : w560912.w307669 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((w560912.w829514 (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, w305471⟩ := (S i).tail s A
  have := w560912.w813828 (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem v607141 (w946033 : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), v234420 (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.v296260 = 1) : ∃ (M' : w322504.{0} K) (φ : M.tov747052.Hom M'.tov747052)
      (hφ : ∀ A : M.Sub Unit, w553964 (M := M') (φ.app Unit A) = w553964 A) (L' : OnePoint K → w559729 M'),
      w182691 p L' ∧ w471880 p L' ∧ (∀ s, dist (L' s) (w842033 φ hφ (L s)) ≤ ρ) ∧
      ∀ y, w105516 L y → w105516 L' (w842033 φ hφ y) := by
  have hC : ∀ i, (S i).N.v296260 ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := w544664 𝒰 (fun i => (S i).N) 1 hC
  have w615437 := w780646 (𝒰 := 𝒰) S hr
  have hφ := U.w156494 (.of_forall fun i => w524309 (S i).φ (S i).w463298) Unit
  have w152509 : ∀ y, w560912.w307669 𝒰 fun i => w842033 (S i).φ (S i).w463298 y := fun y =>
    .w439627 (.of_forall fun i => w560912.w311355 _ _ _ y)
  have diag : ∀ y, w842033 _ hφ y = U.v054060 fun i => w842033 (S i).φ (S i).w463298 y := fun y =>
    (U.w521594 Unit).w192404 _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.v054060 fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => w434031 p fun s s' h k => ?_⟩
  · exact w985535 _ (w615437 _) (w615437 _) fun i => (S i).w906104.w224517 s s' h
  · rw [w844592 p _ _ U hC (fun v i => (S i).T v) fun v _ => w615437 v]
    simp only [fun i => (S i).w906104.w368210 s]
  · have : IsProbabilityMeasure (L (v343061 p s)).v008408 := isProbabilityMeasure_iff_real.2 ((w560912.w501527 _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := w946033 n
    exact w024423 _ (w615437 _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.w845034 _) a
  · rw [diag]
    exact le_of_tendsto' ((U.w521594 Unit).w844922 (w615437 s) (w152509 _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact w772567 _ (w615437 _) (w615437 _) (w152509 y) (fun i => (S i).w906104.w224517 s s' h) fun i => (S i).w990904 s s' y h k
end w357961.w080701.w711531
