module

public import P.M34042
import P.M68785

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem w182691.w044003 (hM : M.v296260 = 1) {L : OnePoint K → w559729 M} (hL : w182691 p L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M' : w322504.{0} K) (φ : M.tov747052.Hom M'.tov747052)
      (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) (L' : OnePoint K → w559729 M'),
      w182691 p L' ∧ w471880 p L' ∧ (∀ s, dist (L' (v343061 p s)) (w322504.w842033 φ hφ (L (v343061 p s))) ≤ ε) ∧
      ∀ y, w105516 L y → w105516 L' (w322504.w842033 φ hφ y) := by
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have small : ∀ n, w711531.w692204 p i₀ 0 - w711531.w692204 p i₀ n ≤ (⟨ε, hε.le⟩ : ℝ≥0) := fun n => by
    have : w711531.w692204 p i₀ 0 < ε := by simpa [w711531.w692204] using hi
    exact (sub_le_self _ (w711531.w315235 i₀ n).le).trans this.le
  obtain ⟨M', φ, hφ, L', w906104, w523976, w305471, w403448⟩ := w711531.v607141 (𝒰 := hyperfilter ℕ)
    (fun n => (w711531.w941905 hM hL i₀ n).some) small (fun n => ⟨_, mul_pos two_pos (w711531.w315235 i₀ n),
      Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
        w711531.w049456 (fun j => (w711531.w315235 i₀ j).le) (w711531.w307233 i₀)⟩) hM
  exact ⟨M', φ, hφ, L', w906104, w523976, fun s => w305471 _, w403448⟩
end w357961.w080701
