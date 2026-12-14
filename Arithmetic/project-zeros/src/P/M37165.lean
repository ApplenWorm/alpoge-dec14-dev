module

public import P.M38338
public import P.M14555
public import P.M38432
public import P.M81687
public import P.M91130
public import P.M09247
public import P.M34069
public import P.M43701
public import P.M23067
public import P.M00916
public import P.M11926
public import P.M05341
public import P.M10658
public import P.M34013

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

theorem w361892 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R → ∀ β : ℝ, β ≤ 1 / 20 →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      ∃ I : w737879 (w := w) sc h η β m (Fin κ) q q₁ (fun α => w891380 η m α.2) (-(kl : ℤ))
          (D + sc.T ^ c) (R' + Θ ^ C) (o + sc.T ^ (-(49 / 50 : ℝ)))
          (Real.sqrt (Fintype.card (w536022 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + v670591 sc 9)
          (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + v670591 sc 2)
          ((e₁ + e + v670591 sc 9) / Real.sqrt (Fintype.card (w536022 κ m)))
          (sc.T ^ (1 / 1000 : ℝ)) 2 0,
        I.y = v243971 1 (fun _ => q) y := by
  obtain ⟨a₁, hA₁⟩ := v476997.w400769 hH
  obtain ⟨a₂, hA₂⟩ := v476997.w780244 hH
  obtain ⟨a₃, w122372⟩ := v476997.w923053 hH
  obtain ⟨a₄, w445722⟩ := v476997.w879007 hH
  refine ⟨max (max a₁ a₂) (max a₃ a₄), fun ce hce => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA₁ ce (by omega)
  obtain ⟨C₂, c₂, h₂⟩ := hA₂ ce (by omega)
  obtain ⟨C₃, c₃, h₃⟩ := w122372 ce (by omega)
  obtain ⟨C₄, c₄, h₄⟩ := w445722 ce (by omega)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), max (max (max c₁ c₂) (max c₃ c₄)) 4000, ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS β hβ W q q₁ _ _ _ w556780 hqW w181936 hq₁ y R' D o U δ e₁ Λ e hR' hD0 w706330
    ho w981542 hδ he₁ he hΛ w609081 w721042 w315701 w775088 w245098 w726839 w974735
  have P₁ := h₁ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl w202795 N R hS W q q₁ w556780 hqW w181936 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 w706330 ho w981542 hδ he₁ he hΛ w609081 w721042 w315701 w775088 w245098 w726839 w974735
  have P₂ := h₂ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl w202795 N R hS W q q₁ w556780 hqW w181936 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 w706330 ho w981542 hδ he₁ he hΛ w609081 w721042 w315701 w775088 w245098 w726839 w974735
  have P₃ := h₃ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl w202795 N R hS W q q₁ w556780 hqW w181936 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 w706330 ho w981542 hδ he₁ he hΛ w609081 w721042 w315701 w775088 w245098 w726839 w974735
  have P₄ := h₄ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl w202795 N R hS W q q₁ w556780 hqW w181936 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 w706330 ho w981542 hδ he₁ he hΛ w609081 w721042 w315701 w775088 w245098 w726839 w974735
  have hκ : 0 < κ := by
    rw [hS.w219194]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hS.ε_pos) 2)
  have hM : 0 < Real.sqrt (Fintype.card (w536022 κ m)) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨((⟨0, hκ⟩ : Fin κ), (0 : Fin (m + 1)))⟩)
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w587115 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have h4 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc : Θ ^ (4000 : ℝ) ≤ sc.T := by
      have h' : Θ ^ (4000 : ℝ) ≤ Θ ^ ((max (max (max c₁ c₂) (max c₃ c₄)) 4000 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le w650868 (by exact_mod_cast (le_max_right _ _))
      rw [Real.rpow_natCast] at h'
      exact le_trans h' hS.w817031
    calc Θ ^ 4 = (Θ ^ (4000 : ℝ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_mul (by linarith), show (4000 : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg w423507 _) hc (by norm_num)
  have w728137 : Real.log (∏ _α : w536022 κ m, (N : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have w263410 : (κ : ℝ) ≤ Θ := hS.w592938
    have w394628 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.w937904]
    have h3 : 0 ≤ Θ ^ 3 := pow_nonneg w423507 3
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.w880545 w587115 (mul_nonneg w423507 (by linarith))
          exact mul_le_mul w263410 w394628 (by positivity) w423507
      _ ≤ Θ ^ 4 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show Θ ^ 4 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [hS.w076532]) h3
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have w768060 : v974137 (v243971 1 (fun _ : w536022 κ m => q) y) (sc.T ^ (1 / 1000 : ℝ)) 2 0 := by
    have := w576979 (q' := fun _ : w536022 κ m => q) 1 y w728137
    rwa [NNReal.coe_one, mul_one] at this
  refine ⟨{
    w575426 := fun α j k => w569818 hS.m_pos α.2 j k
    w153901 := fun α j k => w122401 hS.hη (-(kl : ℤ)) m α.2 j k
    w695988 := fun α j k hk => w364199 hk m α.2 j
    w596659 := fun α j k hk => w453294 (w985204 hS.hη hS.w018422 hβ hk) m α.2 j
    y := v243971 1 (fun _ : w536022 κ m => q) y
    rat := P₁
    w847700 := P₂
    abv := P₃
    upper := fun ζ₁ hG => by
      rw [div_mul_cancel₀ _ hM.ne']
      exact P₄ ζ₁ hG
    mod := w768060
    w639505 := w181936 }, rfl⟩

end w920300.Base
