module
public import P.M41321
public import P.M09036
public import P.M83041
public import P.M27458
public import P.M42796
public import P.M02033
public import P.M74183
public import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w832832
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w312805 (hH : w416668 L) : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504;
      (Fintype.card (w820567 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ w225675 (U.lv.Λ.v749107 U.lv.w117843) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.w536504
  have w916902 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have w881279 : w.w809109 ^ 10 ≤ sc.T := hyp.w654594.2.2.2
  have w628739 : (0 : ℝ) ≤ w.w809109 := by linarith
  have w951789 : (Fintype.card w.D : ℝ) ≤ w.w809109 := w178017.w284840 (w := w)
  have w795580 : (Module.finrank ℚ L : ℝ) = Fintype.card w.D := by
    exact_mod_cast (w178017.v462080 (w := w)).symm
  have w787238 : (10 : ℝ) ^ 20 ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.w809109 ^ 10 := pow_le_pow_left₀ (by norm_num) w916902 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w787238
  have w798550 : w.w809109 ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h := Real.rpow_le_rpow (pow_nonneg w628739 10) w881279 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul w628739,
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [w795580]; exact w951789.trans w798550
  have hcard : (Fintype.card (w820567 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
    hyp.w230057 w787238 hd sc.w971371
  refine ⟨hcard.trans (by nlinarith [pow_nonneg (zero_le_one.trans w857782) 4]), ?_⟩
  have hX : w369767 (fun t γ => U.lv.w117843 γ t) :=
    w369767.v206528 (E := fun o γ => U.lv.w117843 γ o) (E' := fun o α => V α o) U.lv.w802675
  have w982099 : ∀ γ, w369767 (U.lv.w117843 γ) := ((w834876 (E := fun γ o => U.lv.w117843 γ o)).1 hX).1
  have hn₂ : U.sc₂.n = sc.n := U.inner.1.2.1
  have w049951 : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have w146394 : (0 : ℝ) ≤ sc.n * Real.log sc.Y :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans sc.w620384)
  have w469865 : 2 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    have w376869 : (2 : ℝ) ≤ w.w809109 ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w916902 8)
    have hsq : (Fintype.card w.D : ℝ) ^ 2 ≤ w.w809109 ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) w951789 2
    have w754179 : w.w809109 ^ 10 = w.w809109 ^ 2 * w.w809109 ^ 8 := by ring
    nlinarith [pow_nonneg w628739 2]
  have w998640 : ∀ γ, w225675 (U.lv.Λ.part γ (U.lv.w117843 γ)) ^ 2 ≤ 2 * sc.T ^ 2 := by
    intro γ
    have h := U.lv.Λ.w803044 γ (U.lv.w117843 γ) (w982099 γ)
    rw [hn₂, w049951] at h
    have h2 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ sc.T * sc.T := by
      have := mul_le_mul w469865 sc.w746105 w146394 (zero_le_one.trans w857782)
      linarith
    nlinarith
  have hsplit := (w057328.w889322.w558970 U.lv.Λ U.lv.w117843 hX).2.2.2
  rw [hsplit]
  calc ∑ γ, w225675 (U.lv.Λ.part γ (U.lv.w117843 γ)) ^ 2 ≤ ∑ w472892 : w820567 κ Ps sc.n, 2 * sc.T ^ 2 :=
        Finset.sum_le_sum fun γ _ => w998640 γ
    _ = (Fintype.card (w820567 κ Ps sc.n) : ℝ) * (2 * sc.T ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * (2 * sc.T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = sc.T ^ 6 := by ring

end w883580.Field.v690086.w993584.w832832
