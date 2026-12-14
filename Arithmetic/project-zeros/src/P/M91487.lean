module

public import P.M09698
public import P.M36345
public import P.M36238
public import P.M33074
public import P.M88966
public import P.M71475
public import P.M83858

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w838651 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 → 0 ≤ w223642 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    (∀ (α : w536022 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.w514595 sc Q₀ (w437361 g i₀ kl w202795 α))) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : w131897 → w799124 𝓔 N, w369767 X →
      5 * κ * (w625294 m : ℝ) * (w868153 - ε) - w648824.v670591 sc 6 ≤
        w530770 ((w204465 (w := w) 𝓔 N ϖ R).Y X) ((w518276 𝓔 fun α => (J α).tow223076.tow889322).Y X) := by
  obtain ⟨Co, co, ho⟩ := w244910 hH
  obtain ⟨w351293, w817562, hw⟩ := w462652 hH
  obtain ⟨w930921, w550517, w911673⟩ := w222558 hH
  obtain ⟨cs, hs⟩ := w022462 (w930921 + Co) Co
  obtain ⟨w076845, ci, hi⟩ := w746180 hH (co + w817562 + w550517)
  refine ⟨Co + w351293 + w930921 + w076845, co + w817562 + w550517 + ci + cs, ?_⟩
  generalize w517777 : Co + w351293 + w930921 + w076845 = C
  generalize w839225 : co + w817562 + w550517 + ci + cs = c
  intro w sc g hE ε Θ r κ m N w595136 ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w526254 w594416 w390316 Q w307765 w146387 w376242 J w922695 R hR1 w043364
    X hX
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have w813904 := hE.w430472
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) hE.w654594.2.2.2.1
  have w874779 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) w195375
  obtain ⟨R', sc', Q', w970897, w313588, w062886, w745764, hω, hT, hG, hn, w764736, w533394, w187145, w640174, ⟨J'⟩, ⟨K⟩, B, hB⟩ :=
    hi w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) w922695 w223642 w594416
  have hfo : w518834 ((g.β * sc.T) ^ co) Q' := w764736.mono (pow_le_pow_right₀ w813904 (by omega))
  have hfw : w518834 ((g.β * sc.T) ^ w817562) Q' := w764736.mono (pow_le_pow_right₀ w813904 (by omega))
  have w263374 : w518834 ((g.β * sc.T) ^ w550517) Q' := w764736.mono (pow_le_pow_right₀ w813904 (by omega))
  obtain ⟨hle, w303335, w247376⟩ := ho w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795
    (hS.mono (by omega) (by omega)) 𝓔 hinj w223642 w526254 w594416 R
    (le_trans (w739493 ϖ w650868 (by omega)) hR1) w043364 R' w313588 w062886 sc' (w745764.mono (by omega)) hω hT hG hn Q'
    hfo w640174 (fun i => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 (by omega)) w390316) (w533394 i)) K
  have hwit := hw w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) R'
    w313588 w062886 sc' (w745764.mono (by omega)) hω hT hG hn Q' hfw w640174 K J' B hB
  have w295840 := w911673 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 hinj
    w223642 w526254 w594416 Q (fun i => le_trans (w938305 sc w390316 (by omega)) (w146387 i)) w376242 J Q'
    (fun i => le_trans (w938305 sc w390316 (by omega)) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) w874779 _) w390316) (w533394 i))) w640174 w263374 J' _ _ _ hle X B hX hB
  have w721173 := w584267 ε κ m hS.ε_pos hS.w421817 hS.w219194 hS.w562341
  have w387345 := hs sc Θ hS.w076532 (le_trans (pow_le_pow_right₀ w650868 (by omega)) hS.w241964)
  have he0 := w354834 sc 5
  have w439291 := w354834 sc 6
  have e1 := mul_le_mul_of_nonneg_left w303335 he0
  have e2 := mul_le_mul_of_nonneg_left w247376 he0
  ring_nf at w295840 hwit w721173 w387345 e1 e2 ⊢
  linarith

end w920300.Filter
