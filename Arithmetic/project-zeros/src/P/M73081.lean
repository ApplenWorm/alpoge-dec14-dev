module

public import P.M42866
public import P.M43038

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w147515
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w996297 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      -(E.Z ^ k)⁻¹ ≤ w530770 (F.w292559 j) (F.w351293 w) := by
  intro κ k
  obtain ⟨c₁, w363919⟩ := w641658 (L := L)
  refine ⟨max c₁ (k + 2 * κ + 2), ?_⟩
  intro E hE F hM w j hw1 _
  have w400209 : E.v364617 c₁ := v364617.mono (le_max_left _ _) hE
  have w238992 : E.v364617 (k + 2 * κ + 2) := v364617.mono (le_max_right _ _) hE
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) w238992.1
  have w604799 : E.w323743 F.m F.c F.q := (w363919 E w400209 F).1 F.c (by simp) F.q (by simp)
  have w630299 : w920300.w733139 E.w E.sc E.w229224 E.B F.m F.c :=
    ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  have hU := (w180326 F).2.2.1
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.w126749; positivity
  have hg : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ w530770 (w i • F.w292559 i) (F.w292559 j) := by
    intro i
    have h0 := w920300.v476373.w389633 E.ℛ hc1 w630299 w630299 w604799.2.2.2.2 w604799.2.2.2.2 (hU i) (hU j)
    have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw1 i
    have hw0 : (0 : ℝ) ≤ w i := (w i).2
    rw [w126598]
    have h1 : (w i : ℝ) * -(E.sc.e * E.sc.T ^ 2) ≤ w i * w530770 (F.w292559 i) (F.w292559 j) :=
      mul_le_mul_of_nonneg_left h0 hw0
    nlinarith
  have hsum : -((F.M : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ w530770 (F.w292559 j) (F.w351293 w) := by
    have h := w387129.w872657 Finset.univ (fun i => w i • F.w292559 i) (F.w292559 j)
    have hs : ∑ _i : Fin F.M, -(E.sc.e * E.sc.T ^ 2) ≤ ∑ i : Fin F.M, w530770 (w i • F.w292559 i) (F.w292559 j) :=
      Finset.sum_le_sum fun i _ => hg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [w044525]
    show _ ≤ w530770 (w381257 Finset.univ fun i => w i • F.w292559 i) _
    linarith
  have w740289 := w387129.w748420 E k κ w238992
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w806963 : 0 < E.Z ^ k := by positivity
  have w180398 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have w036682 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      calc (F.M : ℝ) ≤ E.Z ^ κ := hM
        _ = E.Z ^ κ * 1 := (mul_one _).symm
        _ ≤ E.Z ^ κ * E.Z ^ κ := mul_le_mul_of_nonneg_left w180398 (by positivity)
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right w740289 w806963.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

end w920300.w541013.w147515

end
