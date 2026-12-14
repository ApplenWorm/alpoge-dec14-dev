module

public import P.M09698
public import P.M97492
public import P.M84702
public import P.M59508
public import P.M71475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w152640 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
      (𝓔.Nonempty → |v477383.w117493 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322) ^ 2 -
            ∑ α : w536022 κ m, w081091 sc.n (w437361 g i₀ kl w202795 α) (w437361 g i₀ kl w202795 α)| ≤ w648824.v670591 sc 6) ∧
        v477383.w117493 (v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)) ≤ w648824.v670591 sc 5 ∧
        ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
        (∀ (α : w536022 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
          Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.w514595 sc Q₂ (w437361 g i₀ kl w202795 α))) →
        ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w437361 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
          Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)
            (w889322.v361912 fun α => (ζ α).tow889322) (w648824.v670591 sc 5) := by
  obtain ⟨w915899, cn, hn⟩ := w931694 hH
  obtain ⟨w189078, cc, hc⟩ := w315723 hH
  obtain ⟨w056596, cl, hl⟩ := w886338 hH
  refine ⟨w915899 + w189078 + w056596, cn + cc + cl, ?_⟩
  generalize w517777 : w915899 + w189078 + w056596 = C
  generalize w839225 : cn + cc + cl = c
  intro w sc g hE ε Θ r κ m N w595136 ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w526254 w594416 Q w307765 w146387 w376242 J
  refine ⟨fun w713276 => hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 w713276 hinj w223642
      w526254 w594416 Q (fun i => w371727 sc (Nat.cast_nonneg _) (by omega) (w146387 i)) w376242 J,
    hc w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 hinj w223642
      w526254 w594416 Q (fun i => w371727 sc (Nat.cast_nonneg _) (by omega) (w146387 i)) w376242 J, ?_⟩
  intro N₁ w832989 hN₁ hN₁' w922695 ζ hζ
  exact hl w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 hinj w223642
    w526254 w594416 Q (fun i => w371727 sc (Nat.cast_nonneg _) (by omega) (w146387 i)) w376242 J N₁ hN₁
    (le_trans (w106515 sc hS.ε_pos (by omega) (by omega)) hN₁') w922695 ζ hζ

end w920300.Filter
