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

theorem w985535 (hy : w560912.w307669 𝒰 y) (h : ∀ i, w560912.w880964 (x i) (y i)) : w560912.w880964 (U.v054060 x) (U.v054060 y) :=
  (U.w675445 hx hy).2.symm.trans ((U.w369019 (.of_forall h)).trans (U.v506958 0).2)

theorem w772567 (hy : w560912.w307669 𝒰 y) (hz : w560912.w307669 𝒰 z) (o : ∀ i, w560912.w880964 (x i) (y i))
    (h : ∀ i, w560912.w746031 (x i) (y i) (z i)) : w560912.w746031 (U.v054060 x) (U.v054060 y) (U.v054060 z) :=
  ((w985535 U hx hy o).w584887 _).2 <| tendsto_nhds_unique ((U.w826453 hz hx).add (U.w826453 hz hy))
    (tendsto_const_nhds.congr fun i => (((o i).w584887 _).1 (h i)).symm)

theorem w024423 {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), v234420 (x i).v008408 g m)
    (a : ℝ) : (U.v054060 x).v008408 {a} ≤ m := by
  set c := a + g / 2 with hc
  have top : (U.v054060 x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.w269943 hx a).le.trans (iInf₂_le _ (by simp only [Set.mem_Iio]; linarith))
  have bot : (U.cls fun i => (x i).step c) ≤ (U.v054060 x).step c := (U.w269943 hx c).ge.trans'
    (le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (Set.mem_Iio.1 hb).le)
  have le : (U.v054060 x).v008408.real (Set.Ico a c) ≤ m.toReal := by
    rw [w077344 _ (by linarith [hc])]
    refine (sub_le_sub (w919496.w472769 top) (w919496.w472769 bot)).trans (le_of_tendsto
      ((U.w466224 _).sub (U.w466224 fun i => (x i).step c)) (h.mono fun i hi => ?_))
    rw [← w077344 _ (by linarith [hc]), show c = a - g / 2 + g by rw [hc]; ring]
    exact ENNReal.toReal_mono hm (hi _)
  calc (U.v054060 x).v008408 {a} ≤ (U.v054060 x).v008408 (Set.Ico a c) := measure_mono (by simp [c, hg])
    _ ≤ m := by rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hm]; exact ENNReal.ofReal_le_ofReal le
end Ultra

variable {K : Type} [Field K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → w559729 M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, w456370 p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem w780646 (s : OnePoint K) : w560912.w307669 𝒰 fun i => (S i).T s := by
  refine w560912.w307669.v886026 fun ε hε => ?_
  obtain ⟨A, hA⟩ := w560912.w307669.w439627 (𝒰 := 𝒰) (x := fun _ => L s) (.of_forall fun _ => rfl) ε hε
  choose y hy hd using fun i => (S i).tail s A
  refine ⟨y, .v415705 (A + ρ) (.of_forall fun i => w560912.v804745.w630759 ((hy i).mono ?_)),
    hA.mono fun i e => (hd i).trans e⟩
  push_cast; linarith [hr i]

include S in
theorem v607141 (w946033 : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), v234420 (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.v296260 = 1) : ∃ (M' : w322504.{0} K) (φ : M.tov747052.Hom M'.tov747052)
      (hφ : ∀ A : M.Sub Unit, w553964 (M := M') (φ.app Unit A) = w553964 A) (L' : OnePoint K → w559729 M'),
      w182691 p L' ∧ w471880 p L' ∧ (∀ s, dist (L' s) (w842033 φ hφ (L s)) ≤ ρ) ∧
      ∀ y, w105516 L y → w105516 L' (w842033 φ hφ y) := by
  obtain ⟨N, ⟨U⟩⟩ := w322504.w544664 𝒰 (fun i => (S i).N) 1 fun i => (S i).mass.le
  have hφ : ∀ A : M.Sub Unit, w553964 (M := N) ((U.v798387 fun i => (S i).φ).app Unit A) = w553964 A := fun A => by
    rw [U.w462131, U.w303562, w024202 (g := fun _ => w553964 A) (.of_forall fun i => (S i).w463298 A), w644400]
  have w428092 (y : w559729 M) : w842033 _ hφ y = U.v054060 fun i => w842033 (S i).φ (S i).w463298 y :=
    (U.w521594 Unit).w192404 _ _ _ _ _ _ (fun _ => rfl) y
  have w615437 (y : w559729 M) : w560912.w307669 𝒰 fun i => w842033 (S i).φ (S i).w463298 y :=
    .w439627 (.of_forall fun i => w186187 _ _ y)
  have w224517 s s' (ne : s ≠ s') :=
    w985535 (U.w521594 Unit) (w780646 S hr _) (w780646 S hr _) fun i => (S i).w906104.w224517 s s' ne
  have : ∀ s, IsProbabilityMeasure (L s).v008408 := fun s =>
    isProbabilityMeasure_iff_real.2 ((w560912.w501527 _).trans hM)
  refine ⟨N, _, hφ, fun s => U.v054060 fun i => (S i).T s, ⟨w224517, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => ?_⟩
  · exact (w844592 p _ _ U (fun i => (S i).mass.le) (fun v i => (S i).T v) fun v _ => w780646 S hr v).trans
      (congrArg U.v054060 (funext fun i => (S i).w906104.w368210 s))
  ·
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => ?_)
    obtain ⟨g, hg, h⟩ := w946033 n
    exact w024423 (U.w521594 Unit) (w780646 S hr _) hg (ENNReal.pow_ne_top (by norm_num))
      (h.mono fun i e => by rw [(S i).law]; exact e.w845034 _) a
  · rw [w428092]
    exact le_of_tendsto ((U.w521594 Unit).w844922 (w780646 S hr s) (w615437 _))
      (.of_forall fun i => ((S i).dist_le s).trans (hr i))
  · rw [w428092]
    exact w434031 p fun s s' ne k => w772567 _ (w780646 S hr _) (w780646 S hr _) (w615437 y)
      (fun i => (S i).w906104.w224517 s s' ne) fun i => (S i).w990904 s s' y ne k
end w357961.w080701.w711531
