module

public import P.M09698
import P.M73920
import P.M71475
import P.M60358
import P.M51699
import P.M48300
import P.M60762

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w065548

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w488895 : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R) (w889322.w780036 (5 * m : ℝ≥0))
        (w648824.v670591 sc 6) := by
  obtain ⟨C₁, c₁, w469651⟩ := w692109
  obtain ⟨c₂, hfl⟩ := w653701.w346124
  obtain ⟨C₃, c₃, w660186⟩ := w324553.w460617
  obtain ⟨c₄, w847660⟩ := w384295.w415365
  obtain ⟨w319233, hfac⟩ := w872074.w037728 (C₁ + 1)
  refine ⟨C₁ + C₃, c₁ + c₂ + c₃ + c₄ + w319233, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 w712974 𝓔 hinj w223642 w279686 w594416 R hR1 w043364 N₁ _ hN₁
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [w712974.w076532]
  obtain ⟨w428888, w032394⟩ := hfac _ (by omega) sc g hE ε Θ r κ m N ϖ i₀ kl w202795 _ w712974
  have w731313 : Θ ^ c₁ ≤ sc.T := (w712974.mono le_rfl (by omega : c₁ ≤ c₁ + c₂ + c₃ + c₄ + w319233)).w241964
  have w820559 : (ϖ : ℝ) * Θ ^ C₁ ≤ R := le_trans (w739493 ϖ w650868 (by omega)) hR1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ w650868) w731313
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w783453 : (1 : ℝ≥0) ≤ ϖ := by
    have h : (1 : ℝ) ≤ ϖ := le_trans w857782 w428888
    exact_mod_cast h
  have hz : ∀ v, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := fun v =>
    w660186 _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl w202795 _ w712974 (by omega) 𝓔 hinj w223642 w279686 w594416 R hR1 v
  have hp := w847660 _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl w202795 _ w712974 N₁
  have hle : ∀ v, Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (v211162 (w := w) m v (w877402 𝓔 N)) (w889322.w780036 (m : ℝ≥0))
      (w648824.v670591 sc 5) := fun v =>
    hfl _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl w202795 _ w712974 𝓔 hinj w223642 w279686 w594416 N₁ hN₁ v
  have key := w469651 w sc g (hE.mono (by omega)) Θ w712974.w076532 w731313 ϖ R w783453 w820559 w043364
    (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (fun v => v211162 (w := w) m v (w877402 𝓔 N)) (m : ℝ≥0) (w648824.v670591 sc 5) hle
    (w354834 sc 5) w428888 (sc.T)⁻¹ (inv_nonneg.mpr w404670.le) (by rw [inv_mul_cancel₀ w404670.ne']) hz hp
  refine Le.v558824 key ?_
  push_cast at w032394
  linarith

end w920300.Filter.w065548
