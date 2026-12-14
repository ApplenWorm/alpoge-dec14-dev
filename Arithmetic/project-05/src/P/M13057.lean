module
public import P.M62941
public import P.M52888
public import P.M68142
public import P.M47806

@[expose] public section

namespace w387988.w206840

open Polynomial w351061 w439130.V.w618655

private theorem w157735 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    50 * (g + 1) + 3 * G (g + 40) ≤ G' g := by
  have h₀ := hG.1.w397981 g
  have h₀' : 1000 ≤ G^[3] g := hG.1.up h₀ (by norm_num)
  have h₁ : g + 40 ≤ G^[3] g := hG.1.v707039 (hG.1.w016201 2 g) (by omega)
  have h₂ : 3 * G (g + 40) ≤ G^[5] g :=
    hG.1.v904578 (hG.1.up (i := 3) (by omega) (by norm_num)) (hG.1.v073861 h₁)
  have h₃ : 50 * (g + 1) ≤ G^[4] g := hG.1.v904578 (by omega) (by omega)
  exact hG.le (hG.1.v707039 (hG.1.up h₃ (by norm_num)) h₂) (by norm_num)

open scoped Classical in
theorem w048536 : w439482 := by
  intro G G' hG w706694 w725415 w107972 g F _ _ τ T p A B hF hT hp hpT hpg hAn w109975 hA hB hAB z hz hL
  have w073579 : ∀ ρ ∈ w558453 τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    · exact hpg i
    · rw [w552640 F τ]
      exact hpg i
  have hR : (w558453 τ p).card ≤ 40 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := p)
    have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  have hN : ((50 * (g + 1) + 3 * G (g + 40) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast w157735 hG g
  refine le_trans ?_ hN
  push_cast
  have hG₁ : (0 : ℝ) ≤ G (g + 40) := Nat.cast_nonneg _
  by_cases w484762 : z ∈ w558453 τ p
  · linarith [w073579 z w484762]
  have hg₁ : (g : ℝ) ≤ (g + 40 : ℕ) := by exact_mod_cast (by omega : g ≤ g + 40)
  have w800715 := w706694 g F hF (g + 40) (w558453 τ p) (by omega) (by omega)
    (fun ρ hρ => (w073579 ρ hρ).trans hg₁) z w484762
  have w974735 := w725415 (g + 40) F τ 20 p A B (by omega) (fun i => (hpg i).trans hg₁)
    (hA.mono (by omega)) (hB.mono (by omega)) hAB z (fun i => hT z hz (p i) (hpT i)) w484762 hL
  have w917961 := w107972 (g + 40) 10 F A B (by omega) hAn w109975 (hA.mono (by omega))
    (hB.mono (by omega)) z (τ z)
  rw [w552640 F τ] at w974735 w917961
  set R := w558453 τ p
  set E := R \ Finset.univ.image p
  have hsub : Finset.univ.image p ⊆ R := Finset.subset_union_left
  have hcard : (R.card : ℝ) = 20 + E.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hE : (E.card : ℝ) ≤ 40 := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hR
  have hdiff : ∑ i, ht (z - p i) ≤ ∑ _i : Fin 20, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun i _ => by
      linarith [w269621 F z (p i), hpg i, Real.log_two_lt_d9]
  have w162762 : ∑ ρ ∈ E, ht (z - ρ) ≤ ∑ w606069 ∈ E, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun ρ hρ => by
      linarith [w269621 F z ρ, w073579 ρ (Finset.sdiff_subset hρ), Real.log_two_lt_d9]
  clear_value E R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff w162762
  rw [hcard] at w800715
  push_cast at w800715 w917961
  have hh := w047952 F z
  have hε : 1 / ((g : ℝ) + 40 + 1) * ht z ≤ 1 / 2 * ht z :=
    mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])) hh
  have w109029 : (E.card : ℝ) * ((g : ℝ) + 1) ≤ 40 * ((g : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  linarith

end w387988.w206840
