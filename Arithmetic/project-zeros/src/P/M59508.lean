module

public import P.M09698
public import P.M67480
public import P.M83470

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w886338 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : w536022 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.w514595 sc Q₂ (w437361 g i₀ kl w202795 α))) →
    ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w437361 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
      Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322) (w889322.v361912 fun α => (ζ α).tow889322) (w648824.v670591 sc 5) := by
  obtain ⟨C, c, hp⟩ := w028150.w634756 hH
  refine ⟨C, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w526254 w594416 Q _ w146387 w376242 J N₁ _ hN₁ hN₁' w922695 ζ hζ
  have hbij : ∀ D : w536022 κ m → ZMod N₁, Function.Bijective fun x : w799124 𝓔 N => w137588 x D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => (y.1, fun α => y.2 α - (((D α).val : ℕ) : ZMod N)), fun x => ?_, fun y => ?_⟩
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [w137588, w961946]
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [w137588, w961946]
  exact w028150.w773326 (w643525 := fun x D => w137588 x D) hbij (fun _ _ => rfl)
    (hp w sc g hE ε Θ r κ m N ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w526254 w594416 Q w146387 w376242 J N₁ hN₁ hN₁' w922695 ζ hζ)

end w920300.Filter
