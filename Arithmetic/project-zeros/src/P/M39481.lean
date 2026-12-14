module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M83958
public import P.M00426
public import P.M59026
public import P.M20420
public import P.M18587
public import P.M45887
public import P.M01949
public import P.M69793
public import P.M52460
public import P.M67785
public import P.M23067

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w595429 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 0 < β → β ≤ 1 / 500 →
    0 < η → η ≤ 1 / 10000 → 1 ≤ r → w211475 η m g → (∀ α k, w314079 η β k → r ≤ g α k) → k₀ ≤ 0 → (m : ℝ) ≤ sc.n →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ → Real.log q ≤ Θ →
    1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → w943200 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ w801927 → 0 ≤ e → e ≤ 1 → w801927 ≤ sc.T ^ (1 / 100 : ℝ) →
    w682268 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => w620148 (w476590 r (g α.1) α.2) (1 / 2))
      (fun α => w684653 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em →
    ∃ S : w737879 w sc h η β r σ₀ q q₁ (fun α => w515581 r (g α.1) α.2) k₀ (10 * (D + sc.T ^ c))
        (10 * R + Θ ^ C) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1)))) (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T)
        (10 * δ + w648824.v670591 sc 9) (C * δ₁ + C * em + w648824.v670591 sc 9) w943200 (10 * w801927 + 300) (10 * em),
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), w551197 w sc q ((w515581 r (g α.1) α.2).w321324 h η),
        (∀ α, w648824.w464626 (ζ α)) ∧
        w623087 S.y (w889322.v361912 fun α => (ζ α).tow889322)
          ((10 * e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨w833587, C₁, h₁⟩ := w457763.w425817 hH
  obtain ⟨w956120, C₂, h₂⟩ := w457763.w761210 hH
  obtain ⟨w725936, h₃⟩ := w457763.w123772 hH
  obtain ⟨w672361, C₄, h₄⟩ := w457763.w448606 hH
  obtain ⟨w071796, C₅, h₅⟩ := w457763.w382649 hH
  obtain ⟨w217276, h₆⟩ := w457763.w806405 hH
  refine ⟨w833587 + w956120 + w725936 + w672361 + w071796 + w217276, max (max C₁ C₂) (max (max C₄ C₅) 1), le_trans (le_max_right _ _) (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨w319233, w405401⟩ := h₅ ce (by omega)
  obtain ⟨c₆, w020633⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233 + c₆, ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ w943200 w801927 em hS hSt hβ hβ' hη w018422 hr w578199 w054873 hk
    hm w354342 hq₁ w620952 hlq hR₁ hR w713276 hrn w898539 w341762 hD w868186 ho hδ hU₁ hU₂ hδ₁ hem w833291 he₀ he₁ hΛ Y
  have H : w457763.v724991 ce (c₁ + c₂ + c₃ + c₄ + w319233 + c₆) Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em :=
    ⟨hS, hSt, hβ, hβ', hη, w018422, hr, w578199, w054873, hk, hm, w354342, hq₁, w620952, hlq, hR₁, hR, w713276, hrn, w898539, w341762, hD, w868186,
      ho, hδ, hU₁, hU₂, hδ₁, hem, w833291, he₀, he₁, hΛ⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hSt.ge
  have hC₁ : C₁ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have w538917 : C₄ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have w400955 : C₅ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ζ, hζ, w752278⟩ := k₃ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  refine ⟨{
    w575426 := fun α j k => w457763.w671011 r hr (g α.1) α.2 j k
    w153901 := fun α j k => w457763.w996150 r hη k₀ (g α.1) (fun k hk => w578199.2 α.1 k hk) α.2 j k
    w695988 := fun α j k hk => w457763.w644968 r (g α.1) (fun k hk => w578199.2 α.1 k hk) α.2 j k hk
    w596659 := fun α j k hk => w457763.w945816 r hr (g α.1) α.2 j k (w054873 α.1 k hk)
    y := w457763.w308241 q₁ Y.y
    rat := v477383.w975957 (k₁ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ hC₁; linarith) le_rfl le_rfl
    w847700 := le_trans (k₂ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y)
      (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
    abv := w920300.w502244.w004620 (by
        have := mul_le_mul_of_nonneg_right w538917 (Nat.cast_nonneg (α := ℝ) r)
        linarith) le_rfl
      (k₄ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y)
    upper := fun ζ₁ hζ₁ => v477383.w879698
      (w405401 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y ζ₁ hζ₁) (by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h₁' := mul_le_mul_of_nonneg_right w400955 hδ₁
        have h₂' := mul_le_mul_of_nonneg_right w400955 hem
        linarith)
    mod := w020633 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
    w639505 := hq₁ }, ζ, hζ, w752278⟩

end w920300.v599355
