module
public import P.M41321
public import P.M83041
public import P.M42752
public import P.M02033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w524491
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w544732 {T x N : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ T) (w595136 : 0 ≤ N)
    (hN : N ≤ T ^ 4 / 2) : N * (2 * x * T + 1) ≤ T ^ 6 := by
  have w254762 : x ≤ T / 10 := by nlinarith
  have h1 : 0 ≤ 2 * x * T + 1 := by positivity
  have w216720 : 0 ≤ T ^ 4 := by positivity
  calc N * (2 * x * T + 1) ≤ T ^ 4 / 2 * (2 * x * T + 1) := mul_le_mul_of_nonneg_right hN h1
    _ ≤ T ^ 4 / 2 * (2 * (T / 10) * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2]

open Classical in
theorem w615508 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s → σ = 1 →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504;
      w225675 (U.lv.Λ.v749107 U.lv.w117843) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp _ U => ?_⟩
  letI := U.lv.w536504
  have hU : w369767 (fun o γ => U.lv.w117843 γ o) :=
    w369767.v206528 (E := fun o γ => U.lv.w117843 γ o) (E' := fun o α => V α o) U.lv.w802675
  obtain ⟨w378539, hI⟩ := w834876.mp hU
  have w374571 : ∀ γ, w521195 (U.lv.Λ.part γ (U.lv.w117843 γ)) ∧ v050344 (U.lv.w117843 γ) (U.lv.Λ.part γ (U.lv.w117843 γ)) :=
    fun γ => ⟨U.lv.Λ.w252960 γ _ (w378539 γ), U.lv.Λ.fix γ _ (w378539 γ)⟩
  have hsum : w225675 (U.lv.Λ.v749107 U.lv.w117843) ^ 2 = ∑ γ, w225675 (U.lv.Λ.part γ (U.lv.w117843 γ)) ^ 2 :=
    (w883580.Field.v690086.w154686 (h := w.tov166225) hI w374571 w374571).2.1
  have w318966 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w916902 : w.w809109 ^ 10 ≤ sc.T := hyp.w654594.2.2.2
  have w877290 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have w951789 : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w336675 : (1 : ℝ) ≤ w.w809109 := by linarith
  have w780940 : ((Fintype.card w.D : ℝ) ^ 2) ^ 2 ≤ sc.T := by
    calc ((Fintype.card w.D : ℝ) ^ 2) ^ 2 = (Fintype.card w.D : ℝ) ^ 4 := by ring
      _ ≤ w.w809109 ^ 4 := pow_le_pow_left₀ w579870 w951789 4
      _ ≤ w.w809109 ^ 10 := pow_le_pow_right₀ w336675 (by norm_num)
      _ ≤ sc.T := w916902
  have w787238 : (10 : ℝ) ^ 20 ≤ sc.T := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ w.w809109 ^ 10 := pow_le_pow_left₀ (by norm_num) w877290 10
      _ ≤ sc.T := w916902
  have w958299 : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have w628739 : (0 : ℝ) ≤ w.w809109 := by linarith
    have h1 : w.w809109 = (w.w809109 ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w628739]; norm_num
    have hD : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by exact_mod_cast w.v462080
    rw [← hD]
    calc (Fintype.card w.D : ℝ) ≤ w.w809109 := w951789
      _ = (w.w809109 ^ 10) ^ ((1 : ℝ) / 10) := h1
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) w916902 (by norm_num)
  have hcard := hyp.w230057 w787238 w958299 (w816080.w971371 sc)
  have hn : U.sc₂.n = sc.n := U.inner.1.2.1
  have hY : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have w998640 : ∀ γ, w225675 (U.lv.Λ.part γ (U.lv.w117843 γ)) ^ 2 ≤
      2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
    intro γ
    have h := U.lv.Λ.w803044 γ _ (w378539 γ)
    rw [hn, hY] at h
    have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.w746105
    have w469865 : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by positivity
    calc _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := h
      _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) + 1 := by ring
      _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
        gcongr
  rw [hsum]
  calc ∑ γ, w225675 (U.lv.Λ.part γ (U.lv.w117843 γ)) ^ 2
      ≤ ∑ w472892 : w820567 κ Ps sc.n, (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) :=
        Finset.sum_le_sum fun γ _ => w998640 γ
    _ = (Fintype.card (w820567 κ Ps sc.n) : ℝ) * (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 6 := w544732 w318966 (by positivity) w780940 (Nat.cast_nonneg _) hcard

end w883580.Field.v690086.w993584.w524491
