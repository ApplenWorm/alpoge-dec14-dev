module

public import P.M79457
public import P.M74885
public import P.M33010
public import P.M69900

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace w920300.v493898.w394665.w878180
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898 w920300.v493898.w925054

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w530004 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    w189047.w321324 (w189047.w225257 g) h η j μ ≤ 1 := by
  unfold w189047.w321324 w189047.w225257
  split_ifs <;> simp

theorem w303745 {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    w826752 f h η β j μ ≤ 1 := by
  rcases w328910 f h η β j μ with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

theorem w177219 {N k : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    w183593 (n := k) f h η t j μ ≤ k := by
  unfold w183593
  simp only [Finset.sum_apply]
  calc ∑ c : Fin k, w189047.w321324 (w189047.w225257 fun x => f t x - (c : ℕ)) h η j μ
        ≤ ∑ _c : Fin k, (1 : ℝ≥0) := Finset.sum_le_sum fun c _ => w530004 _ _ _ _ _
    _ = k := by simp

theorem w444683 {N k M r G : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    r + k ≤ N * (k * M) * (r + 1) * G := by
  have h1 : k ≤ N * (k * M) := by
    calc k = 1 * (k * 1) := by ring
      _ ≤ N * (k * M) := by gcongr
  calc r + k ≤ k * (r + 1) := by nlinarith
    _ ≤ N * (k * M) * (r + 1) := by gcongr
    _ = N * (k * M) * (r + 1) * 1 := by ring
    _ ≤ N * (k * M) * (r + 1) * G := by gcongr

omit [IsGalois ℚ L] in
theorem w468627 {N k M r : ℕ} {S : ℝ}
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (β : Fin N × Fin k × Fin M) : (r : ℝ) + k ≤ S := by
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨AlgEquiv.refl⟩
  have := w444683 (r := r) (Fin.pos β.1) (Fin.pos β.2.1) (Fin.pos β.2.2) hG
  calc (r : ℝ) + k = ((r + k : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this
    _ ≤ S := hcard

theorem w460826 {r : ℕ} {h μ : ℝ} (hh : 0 < h) (h1 : h ≤ μ) (h2 : μ ≤ 1.4 * h) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w920300.w047857.w687699 r i).toNNReal ≤ (r : ℝ≥0) := by
  have hx1 : 2 * μ / (3 * h) ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num at h2; linarith
  have hx0 : 0 ≤ 2 * μ / (3 * h) := div_nonneg (by linarith) (by positivity)
  have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
  unfold w920300.w047857.w687699
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) hi, mul_nonneg hx0 hr]

theorem w444794 (hW : w883580.w356041) {ω : v052466} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : w875043 ω n k f β₀ h η) {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ)
    (w713276 : w826752 f h η β j μ ≠ 0) : 0 ≤ μ ∧ μ ≤ 2 * h := by
  obtain ⟨-, h1, h2⟩ := w771419 hW hw hP β j μ w713276
  have hh : 0 < h := hw.1
  norm_num at h2
  constructor <;> linarith

theorem w953827 (w : w178017 L) {ω : v052466} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (w357697 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (w054873 : w875043 ω n k f β₀ h η) (w683593 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    w263960 ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • w305071 (n := k) f h η r ν.1 ν.2.1 := by
  have hD : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Module.finrank_eq_card_basis w.b, Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank]
  refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP => w683593 P hP⟩
  · exact w591781 (w083825 (w493063 w054873 α.1) (w399970 w054873 α.1.1) α.2.1) c₀
  · have w573381 : (c₀ • w305071 (n := k) f h η r α.1 α.2.1) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le w357697).trans ?_
      simp only [w305071, w631223]
      have hb := w303745 f h η α.1 m μ
      have hs : ((r - (α.2.1 : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r _
      exact add_le_add ((mul_le_of_le_one_right zero_le hb).trans hs) (w177219 f h η α.1.1 m μ)
    calc ((c₀ • w305071 (n := k) f h η r α.1 α.2.1) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast w573381
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := w468627 hcard α.1
  · calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) : ℝ)
        = (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) := by
          simp only [Fintype.card_prod, Fintype.card_fin, hD]; push_cast; ring
      _ ≤ S := hcard

theorem w406402 (hW : w883580.w356041) {ω : v052466} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (w357697 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (w054873 : w875043 ω n k f β₀ h η) (w683593 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    w263960 ω S n fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • w599257 (n := k) f h η r h ν.1.1 ν.1.2 := by
  have hh : 0 < h := w054873.1
  refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, hcard, fun P hP => w683593 P hP⟩
  · exact w591781 (w836381 hh (w493063 w054873 α.1.1) (w399970 w054873 α.1.1.1)
      (fun j μ w713276 => w444794 hW w054873 hP α.1.1 j μ w713276) α.1.2) c₀
  · have w573381 : (c₀ • w599257 (n := k) f h η r h α.1.1 α.1.2) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le w357697).trans ?_
      simp only [w599257, w604572]
      rw [add_comm (r : ℝ≥0)]
      refine add_le_add (w177219 f h η α.1.1.1 m μ) ?_
      rcases w328910 f h η α.1.1 m μ with h0 | h1
      · rw [h0, mul_zero]; exact zero_le
      · obtain ⟨-, hμ1, w989617⟩ := w771419 hW w054873 hP α.1.1 m μ (by rw [h1]; exact one_ne_zero)
        rw [h1, mul_one]; exact w460826 hh hμ1 w989617 α.1.2
    calc ((c₀ • w599257 (n := k) f h η r h α.1.1 α.1.2) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast w573381
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := w468627 hcard α.1.1

end w920300.v493898.w394665.w878180
