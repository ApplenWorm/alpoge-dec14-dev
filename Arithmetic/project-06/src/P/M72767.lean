import P.M59151
import P.M55066

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v033979
open w357961 MvPolynomial NumberField v896959 Module w735106.v105787

private theorem w331559 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (w751433 z U V l)) = w751433 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem w968631 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (w170455 ρ u m i)) = w170455 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [w170455, map_rename]
  · simp [w170455]

private theorem w217616 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open w735106.v105787.w604267 in
theorem w952149 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    v538031 e₀ (w096240 B k) F ≤ J →
    2 ≤ w281795 F ∧ 0 < J ∧ v538031 e₀ (B (w368313 k)) F ≤ 2 * J ∧
    (B (w368313 k) : ℝ) * Real.log (9 * w281795 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * w281795 F ^ 2) ≤ J ∧ Real.log (9 * w281795 F) ≤ J / 4 := by
  intro F _ _ B k J hk w513829
  obtain ⟨hb, hmono, -, w800715, -⟩ := w539082 e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (w368313 k) := Nat.cast_nonneg _
  have hq : (w096240 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (w368313 k) + 1) := by
    simp only [w096240, w368313]
    push_cast
    ring
  have w094685 : 100 * ((B (w368313 k) : ℝ) + 1) ≤ w096240 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (w368313 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have w423175 : 100 * (k : ℝ) ≤ w096240 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have w393422 := w800715 (w096240 B k) 1 he
  rw [pow_one] at w393422
  have hab : 0 ≤ Real.log (finrank ℚ F) * w836812 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + w836812 F ≤ (1 + Real.log (finrank ℚ F) + w836812 F) := by
    nlinarith
  have w681560 : (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤ J := by
    linarith
  have w158248 : 100 * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
      (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w632629 : 0 < J := by linarith
  have hμ := w001438 F
  have w196687 := w322940 F
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have w320922 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * w281795 F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + w836812 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have w831488 : Real.log (9 * w281795 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + w836812 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, w632629, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (w836812 F) := Real.one_le_exp hb
    unfold w281795
    nlinarith
  · have hle : B (w368313 k) ≤ w096240 B k := by
      have : (B (w368313 k) : ℝ) ≤ w096240 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (w368313 k) : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
        (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
        (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem w486392 (hE : w890842) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : w213642 (fun F _ _ ι κ _ _ => w265919 F ι κ) e₀ n (3 * a) B) :
    w213642 (fun F _ _ ι κ _ _ => w509073 F ι κ) e₀ n a (w096240 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak w513829
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM w354958
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, w632629, w285666, hB', w394241, w847376⟩ := w952149 he F B k J hk w513829
  have w816570 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ w370835 (z (u j)) ≤ w370835 U ∧
      w168457 U ≤ w168457 (z (u j)) + Real.log (9 * w281795 F) ∧ w168457 V ≤ w168457 (z (u j)) + Real.log (9 * w281795 F) ∧
      w168457 m ≤ Real.log (9 * w281795 F ^ 2) ∧ w370835 m ≤ Real.log (9 * w281795 F ^ 2) :=
    fun j => w715643 (w277623 hE) w157788 F (z (u j)) (hu j j.2).2.1
  choose U V m w375108 using w816570
  have w966832 : k ≤ w368313 k := by unfold w368313; nlinarith
  have w055344 : 3 * k ≤ w368313 k := by unfold w368313; nlinarith
  have w179842 : Fintype.card (w203952 ι s) ≤ 3 * a := by
    simp only [w203952, Fintype.card_sum, Fintype.card_fin]
    omega
  have w826264 : Fintype.card (w464163 κ s) ≤ 3 * a := by
    simp only [w464163, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (w368313 k) ≤ w096240 B k := by
    unfold w096240 w368313
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have w240261 := w008678 F ι s J z u τ U V w632629 w847376 hz fun j => ⟨(w375108 j).2.2.2.2.1, (w375108 j).2.2.2.2.2.1⟩
  have w721173 := w150684 F ι κ s k (w096240 B k) (B (w368313 k)) J z ρ u U V m hk hQ w632629 hρ fun j =>
    ⟨(w375108 j).1, (mul_le_mul_of_nonneg_left (w375108 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', w643666⟩ := w942500 F ι s k J z u g γ M U V m hk hs w632629 w394241
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM w354958
    fun j => ⟨(w375108 j).2.1, (w375108 j).2.2.1, (w375108 j).2.2.2.1, (w375108 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, w225853⟩ := hB F (w203952 ι s) (w464163 κ s) s (w368313 k) (2 * J) w179842 w826264
    (by omega) (by omega) w285666 (w751433 z U V) (w170455 ρ u m) (w903972 u s) g (w418742 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) w240261 w721173 hst hM' w643666
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt w966832 hkp, ?_⟩
  rw [w331559, w968631] at w225853
  refine w496967 w756679 w257237 (w738128 w257237 w842953) w547455 w842953 w130396
    w297168 p ι κ n s k (w368313 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn w055344 ?_ (fun j hj => (hu j hj).1) w225853
  have w728137 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact w217616 _ w728137

end w439130.w906888.v033979
