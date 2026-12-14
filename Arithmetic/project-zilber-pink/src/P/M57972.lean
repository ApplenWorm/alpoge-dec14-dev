module

public import P.M34042
import P.M68785

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem w182691.w044003 (hM : M.v296260 = 1) {L : OnePoint K → w559729 M} (hL : w182691 p L)
    {ε : ℝ} (hε : 0 < ε) : ∃ (M' : w322504.{0} K) (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) (L' : OnePoint K → w559729 M'),
      w182691 p L' ∧ w471880 p L' ∧ (∀ s, dist (L' (v343061 p s)) (w322504.w842033 φ hφ (L (v343061 p s))) ≤ ε) ∧
      ∀ y, w105516 L y → w105516 L' (w322504.w842033 φ hφ y) := by
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt))
  have w := w711531.w315235 (p := p) i₀
  have h0 : w711531.w692204 p i₀ 0 < ε := by simpa [w711531.w692204, inv_pow] using hi
  obtain ⟨M', φ, hφ, L', h⟩ := w711531.v607141 (𝒰 := hyperfilter ℕ) (ρ := ⟨ε, hε.le⟩)
    (fun n => (w711531.w941905 hM hL i₀ n).some) (fun n => show _ ≤ ε by linarith [w n])
    (fun n => ⟨_, mul_pos two_pos (w n), Eventually.filter_mono hyperfilter_le_cofinite <|
      Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop n).mono fun _ =>
        w711531.w049456 (w · |>.le) (w711531.w307233 i₀)⟩) hM
  exact ⟨M', φ, hφ, L', h.1, h.2.1, fun _ => h.2.2.1 _, h.2.2.2⟩
end w357961.w080701
