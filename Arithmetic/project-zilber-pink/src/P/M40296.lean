module
public import P.M67883
public import P.M83041
public import P.M02033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w057328
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace v028199

theorem w018755 {d : ℕ} (hd : 4 ≤ d) : 3 * d ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem w953730 {d : ℕ} {T : ℝ} (h2 : (2 : ℝ) ^ d ≤ T) (hT : 100 ≤ T) :
    3 * (d : ℝ) ≤ T := by
  rcases le_or_gt d 33 with hd | hd
  · have : (d : ℝ) ≤ 33 := by exact_mod_cast hd
    linarith
  · have h3 : ((3 * d : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast w018755 (by omega)
    push_cast at h3
    linarith

end v028199

theorem w891236 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ sc.T ^ 4 ∧
      (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
        (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) ≤ sc.T ^ 8 := by
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s h
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have hcard : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) =
      (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * (sc.n : ℝ) + 1)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    push_cast
    ring
  rcases Ps.eq_empty_or_nonempty with hPs | ⟨p, hp⟩
  · rw [hcard, hPs]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨by positivity, by positivity⟩
  set d : ℕ := Fintype.card w.D with w760176
  have w641150 : (Module.finrank ℚ L : ℝ) = d := by exact_mod_cast Module.finrank_eq_card_basis w.b
  have hP : (Ps.card : ℝ) ≤ d * sc.T := by rw [← w641150]; exact h.w336922
  have hP1 : (1 : ℝ) ≤ Ps.card := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
  have hk : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  have hn : (sc.n : ℝ) ≤ sc.T := sc.w971371
  have hm : 2 * (sc.n : ℝ) + 1 ≤ 3 * sc.T := by linarith
  have w682118 : (2 : ℝ) ^ d ≤ sc.T := by
    obtain ⟨-, -, w790002, -⟩ := h.w473136 p hp
    have h2 : (2 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.two_le
    exact (pow_le_pow_left₀ (by norm_num) h2 d).trans w790002
  have w658379 : 3 * (d : ℝ) ≤ sc.T := v028199.w953730 w682118 hT
  have w110546 : (1 : ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hP
      linarith
    · exact_mod_cast h0
  have w958299 : (d : ℝ) ≤ sc.T := by linarith
  have hA : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ 3 * d * sc.T ^ 3 := by
    rw [hcard]
    calc (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * (sc.n : ℝ) + 1))
        ≤ (d * sc.T) * (sc.T * (3 * sc.T)) :=
          mul_le_mul hP (mul_le_mul hk hm (by positivity) w404670) (by positivity) (by positivity)
      _ = 3 * d * sc.T ^ 3 := by ring
  have w819175 : (0 : ℝ) ≤ Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · calc (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ 3 * d * sc.T ^ 3 := hA
      _ ≤ sc.T * sc.T ^ 3 := by gcongr
      _ = sc.T ^ 4 := by ring
  · have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.w746105
    have w469865 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ w110546
    have w296098 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * sc.T := one_le_mul_of_one_le_of_one_le w469865 (by linarith)
    have hmul : 2 * (d : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ 2 * (d : ℝ) ^ 2 * sc.T :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have w512847 : 2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ 3 * (d : ℝ) ^ 2 * sc.T := by
      have : 2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y = 2 * (d : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) := by ring
      linarith
    calc (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) * (2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1)
        ≤ (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) * (3 * (d : ℝ) ^ 2 * sc.T) :=
          mul_le_mul_of_nonneg_left w512847 w819175
      _ ≤ (3 * d * sc.T ^ 3) * (3 * (d : ℝ) ^ 2 * sc.T) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = (3 * d) * (3 * d) * d * sc.T ^ 4 := by ring
      _ ≤ sc.T * sc.T * sc.T * sc.T ^ 4 := by gcongr
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)

end w883580.Field.v690086.w993584.w057328
