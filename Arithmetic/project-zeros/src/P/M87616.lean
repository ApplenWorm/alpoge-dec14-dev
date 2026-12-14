module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M37109
public import P.M66881
public import P.M62665
public import P.M83468
public import P.M37787
public import P.M36219
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w062526 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → w189047)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n →
    (∀ α, (a α).v364617 m 0 (w355499 η)) → (∀ α, (b α).v364617 r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q₂ : ℝ) * sc.T ^ 10 ≤ q →
    (q₁' : ℝ) * sc.T ^ 10 ≤ q₁ → (q₁' : ℝ) * sc.T ^ 10 ≤ q₂ → (q₃ : ℝ) * sc.T ^ 10 ≤ q₁' → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    Real.log q ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ → 0 ≤ D → D ≤ h * sc.T → w943200 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ w801927 → 0 ≤ e → e ≤ 1 → w801927 ≤ sc.T ^ (1 / 100 : ℝ) →
    w682268 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em →
    Nonempty (w740721 w sc h η σ q q₂ q₃ a b (1 / 2) (1 / 2) (D + sc.T ^ c) (R + Θ ^ C)
      (o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card σ)) (e + w648824.v670591 sc 9) (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + w648824.v670591 sc 9)
      (C * δ₁ + C * em + w648824.v670591 sc 9) w943200 (w801927 + 20) em) := by
  obtain ⟨w833587, C₁, h₁⟩ := w594127.w425817 hH
  obtain ⟨w956120, C₂, h₂⟩ := w594127.w761210 hH
  obtain ⟨w725936, h₃⟩ := w594127.w123772 hH
  obtain ⟨w672361, h₄⟩ := w594127.w448606 hH
  obtain ⟨w071796, C₅, h₅⟩ := w594127.w382649 hH
  obtain ⟨w217276, h₆⟩ := w594127.w806405 hH
  refine ⟨w833587 + w956120 + w725936 + w672361 + w071796 + w217276, max (max C₁ C₅) (max C₂ 1), (le_max_right C₂ 1).trans (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨w319233, w405401⟩ := h₅ ce (by omega)
  obtain ⟨c₆, w020633⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233 + c₆, ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em
    x1 w838305 w862646 w023185 w330657 w291764 w252284 w736149 w023526 w605161 w083317 w529538 w566908 w324637 w320195 w606293 w638747 w489281 w865680 w196100 w401455 w688768 w461860 w372952 w071323 w283371 w069990 w930564 w025071 w199991 w206909 w862319 Y
  have H : w594127.v724991 ce (c₁ + c₂ + c₃ + c₄ + w319233 + c₆) Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁
      w943200 w801927 em :=
    ⟨x1, w838305, w862646, w023185, w330657, w291764, w252284, w736149, w023526, w605161, w083317, w529538, w566908, w324637, w320195, w606293, w638747, w489281, w865680, w196100, w401455, w688768, w461860, w372952, w071323, w283371, w069990, w930564, w025071, w199991, w206909, w862319⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w838305.ge
  obtain ⟨w872185, w791017, w124710, w446229, w752278⟩ := k₃ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  exact ⟨{
    y := w648824.w581646 (1 / 2) (fun _ : σ => q₂) Y.y
    rat := v477383.w975957 (k₁ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ ((le_max_left C₁ C₅).trans (le_max_left _ (max C₂ 1))); linarith) le_rfl le_rfl
    w847700 := (k₂ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₂ 1).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    w305471 := ⟨w872185, w791017, w124710, w446229, w752278⟩
    abv := k₄ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
    upper := fun ζ hζ => v477383.w879698 (w405401 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y ζ hζ) (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h₁' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) w069990
      have h₂' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) w930564
      linarith)
    mod := w020633 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y }⟩

end w920300.v599355
