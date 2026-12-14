import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open MvPolynomial NumberField Module Matrix Height w439130.V.v817492 w439130.V.w618655 w439130.V.w121505
open Fintype (card)

private theorem w340637 (a β : ℕ) : a ^ 2 ≤ w252182 a β := by
  unfold w252182
  have h₁ : a ^ 2 ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) h₁)

private theorem w824863 (a β : ℕ) : w314825 0 (w252182 a β) ^ 2 ≤ w442725 a β := by
  unfold w442725
  have h : 1 ≤ w314825 0 (w252182 a β) := Nat.one_le_two_pow
  exact Nat.pow_le_pow_right h (by norm_num)

private theorem w802002 (K : Type) [Field K] [CharZero K] (x : Fin 0 → K) :
    w693344 (Fin.elim0 : Fin 0 → Derivation ℚ K K) x ≠ 0 := by
  unfold w693344
  simp [Matrix.det_isEmpty]

theorem w080384 : w767359 := by
  intro hlift w262821 hreg w855606 hrows hbasis F σ _ _ _ a β X L r 𝒢 𝒢' ε c ξ hX hs hσ hR hT hc he hU halg
  have hcard : 𝒢'.s ≤ 𝒢.s := by
    simpa using Fintype.card_le_of_surjective _ he
  have hy : ∀ k, 𝒢'.w799124 X (L + w353121 (w442725 a β) 1) ((ε.j ∘ c) k) ∧
      ∃ q : ℚ, 𝒢'.z.val ((ε.j ∘ c) k) = q := by
    intro k
    refine ⟨(hreg F 𝒢' 0 X L).1 _ _ _ (by omega) le_rfl (Nat.le_add_right _ _)
      (w855606.1 ℚ F 𝒢 𝒢' ε X L _ (hc k)), 𝒢.z.val (c k), ?_⟩
    rw [Function.comp_apply, (ε.val _ (hc k).1).2, eq_ratCast]
  have w908846 : LinearIndependent F (𝒢'.w581994 (𝒢'.D ∘ ε.e) (ε.j ∘ c)).row := by
    refine hrows F 𝒢' (Fin 𝒢.s) _ ε.e (ε.j ∘ c) ε.e.injective fun k => ?_
    obtain ⟨m, hm⟩ := hT k
    exact ⟨m, by simp [hm, ε.coord]⟩
  have w067769 : w779523 (w252182 a β) (ε.j ∘ c) (ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r)) ξ := by
    have h : ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r) = Fin.elim0 := funext fun i => i.elim0
    rw [h]
    exact halg
  exact hlift F 𝒢' (w252182 a β) (w442725 a β) X (L + w353121 (w442725 a β) 1) 0 (σ ⊕ Fin r)
    (σ × Fin (finrank ℚ F)) (Fin 𝒢.s) ξ (ε.j ∘ c) Fin.elim0 Fin.elim0 (𝒢'.D ∘ ε.e)
    (w824863 a β) (hcard.trans (hs.trans (w340637 a β)))
    (w262821 F 𝒢 𝒢' ε _ X _ 6 he hR) hU (hbasis hreg ℚ F 𝒢 𝒢' ε X _ he hX)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact hσ.trans (w340637 a β)) hy
    (fun k => k.elim0) (fun i => i.elim0) (w802002 _ _) w908846 w067769

end w439130.V.w121505.w416015.w139989
