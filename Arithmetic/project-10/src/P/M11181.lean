module
public import P.M55102
public import P.M28933

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open w473278 in
theorem w460287 : w676053 := by
  intro C hC w855251 w582620 hY hH hE W L M N f a hΔ hL hN hMN w462166 hf t δ hδ hinj
  push_cast
  have w819175 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := w462166.2.1
  have w522544 : ∀ i, δ i ∈ Gamma0 M := fun i => w046475 hMN (hδ i)
  have w684996 := w635302 hE hY hH hΔ hL hM hf w462166
  have w233962 : ∀ τ : ℍ,
      w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a (w851535 N • τ)) =
      w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a τ) := fun τ => by
    rw [w737015 hE hM hMN hf τ]
  have w669869 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a ((δ i * ρ) • τ)) =
        w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => w187078 hE hY hM hf ha (w522544 i) (w522544 j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w463900 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  by_cases w443466 : 5 ≤ N
  · obtain ⟨w, w561134, w930082, w904190⟩ := w855251 N w443466
    obtain ⟨s, hs, w715668⟩ := w582620 N hN
    have hbound := hC N w _ hN w561134 w684996 (fun τ => w930082 _ (w765254 N) τ)
      w233962 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * (C : ℝ) * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg w819175 w463900
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ w713276
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => w713276 (by rw [h])
        exact (w669869 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (w715668 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (w715668 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((w904190 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, w930082 _ (hδ i), w930082 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have w880662 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN w684996 w684996 w233962 w233962 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg w819175 w463900)
      linarith
    · intro i j hij
      exact (w669869 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end w387988
