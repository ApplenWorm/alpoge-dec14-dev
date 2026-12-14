module

public import P.M09698
public import P.M63784
public import P.M05204
public import P.M71475
public import P.M67785
public import P.M21759

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w315723 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
      v477383.w117493 (v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)) ≤ w648824.v670591 sc 5 := by
  obtain ⟨w779472, cs, hs⟩ := w039189.shift hH
  obtain ⟨w145145, cm, hm⟩ := w039189.small hH
  refine ⟨w779472 + w145145, cs + cm, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w526254 w594416 Q _ w146387 w376242 J
  refine hm w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 hinj w223642
    w526254 w594416 Q (fun i => w371727 sc (Nat.cast_nonneg _) (by omega) (w146387 i)) w376242 J ?_
  intro N₁ _ hN₁ X D hXD
  have hle := v477383.w920738 (hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega))
    𝓔 hinj w223642 w526254 w594416 Q (fun i => w371727 sc (Nat.cast_nonneg _) (by omega) (w146387 i)) w376242 J N₁ hN₁) 1
  have h2 := hle.2 X D hXD
  have hD : w369767 D := hXD.snd
  have w469651 : (v477383.w145985 1 (v477383.w062687 1 id (v477383.v665726 : w889322 w (w536022 κ m → ZMod N₁)))).Y D = 0 := by
    show v036057 w.A.tow058570 1 ((v477383.v665726 : w889322 w (w536022 κ m → ZMod N₁)).Y D ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => id (D o)) = 0
    rw [one_smul]
    exact v477383.w080651 (v477383.v665726 : w889322 w (w536022 κ m → ZMod N₁)) D hD
  rw [w469651, w360789, w360789] at h2
  exact h2

end w920300.Filter
