module
public import P.M86189
public import P.M45669
public import P.M32498
public import P.M64761
public import P.M61340

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w832046 : Prop :=
  ∃ (c : ℕ) (C C₁ C₂ C₃ C₄ : ℝ), ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z : ℝ} {R₀ : ℕ} {Θ w683295 US zc : ℝ} {q₂ : ℕ} [NeZero q₂] {ε : ℝ},
    v037641 h η β r k₀ → w648824.w841544 sc →
    ∀ s : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    v477383.w142918 w097933 S₁ w480636 → Real.log q ≤ z → 1 ≤ z →
    w841399 h * w288658 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) + C * Real.sqrt (w021946 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ → w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10 →
    0 ≤ R → 1 ≤ S₁ →
    w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₂ → 4 ^ w021946 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (v542217 (w655082 h q' R₀ (v640107 (β := β) s.y)) (R₀ / (w841399 h * w288658 β r) + C₁ * (Real.sqrt (w021946 β r + 1) * o + w480636 + 1))
      ((∑ l, (w398373 β r l : ℝ)) * D + C₁ * w841399 h * w288658 β r * (w021946 β r + 1) * (ν + o + 1) ^ 2 +
        C₁ * R₀ * Real.log (2 * R₀) / (w841399 h * w288658 β r) + C₁ * (w021946 β r + 1) ^ 2 * S₁ ^ 6 * Real.log w097933)
      (C₁ * (Real.sqrt (w021946 β r + 1) * o + w480636 + 1 / (w841399 h * w288658 β r)))) ∧
    v974137 (w655082 h q' R₀ (v640107 (β := β) s.y)) S 2 (2 / (w841399 h * w288658 β r)) ∧
    (w648824.w974681 sc (fun x : w386538 Φ β r => (w459410 (β := β) h η w914655 x).w321324 h η)
      (w655082 h q' R₀ (v640107 (β := β) s.y)) lo (U - C₂ * Real.log sc.T - 2 * w021946 β r)
      (δ + C₂ * w648824.v670591 sc 7 + C₂ * η * Real.sqrt (r * Θ) + C₂ * Real.sqrt (w021946 β r + 1) * o + C₂ * w480636)) ∧
    (w683295 ≤ Real.log q → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) → ∀ J : ∀ α : Φ × Fin (r + 1), w.w514595 sc q ((w914655 α).w321324 h η),
      w623087 s.y (w889322.v361912 fun α => (J α).tow223076.tow889322) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : w386538 Φ β r, w.w514595 sc q' ((w459410 (β := β) h η w914655 x).w321324 h η),
        w623087 (w655082 h q' R₀ (v640107 (β := β) s.y)) (w889322.v361912 fun x => (J' x).tow223076.tow889322)
          ((C₃ * ε + C₃ * w648824.v670591 sc 7 + C₃ * η * Real.sqrt (r * Θ) + C₃ * Real.sqrt (w021946 β r + 1) * o + C₃ * w480636) * Real.sqrt (Fintype.card (w386538 Φ β r)) + C₃ * (Real.sqrt (w021946 β r + 1) * (o + w480636) + 1 / (w841399 h * w288658 β r) + w648824.v670591 sc 7))) ∧
    (∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₂ ((w053920 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
      Le w961946 (w655082 h q' R₀ (v640107 (β := β) s.y)) (w889322.v361912 fun x => (ζ x).tow889322)
        ((8 * δ₁ + C₄ * w648824.v670591 sc 8 + C₄ * η * Real.sqrt (r * Θ) + C₄ * Real.sqrt (w021946 β r + 1) * o + C₄ * w480636 +
          C₄ * (w021946 β r + 1) * (e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (w386538 Φ β r))))

theorem w663550 : w832046 := by
  obtain ⟨C₁, h₁⟩ := w769977
  obtain ⟨c₂, C₂, h₂⟩ := w744871
  obtain ⟨c₃, C₃, h₃⟩ := w306429
  obtain ⟨c₄, C₄, h₄⟩ := w930080
  refine ⟨max c₂ (max c₃ c₄), max (max C₁ C₂) (max C₃ C₄), C₁, C₂, C₃, C₄, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ w914655 k₀ D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z R₀ Θ w683295 US zc q₂ _ ε
    hN hT s hq w097701 w106278 hz w922698 hR₀ w939802 hS₁ hD w221876 hS1 w907243 w315701 w100591 hq₂ w271792 w641307 w112554
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hA : 0 ≤ (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) :=
    add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hS1))
  have hB : (0 : ℝ) ≤ w021946 β r + 1 := by positivity
  have ha : 0 ≤ w841399 h * w288658 β r := by
    have := hN.h_pos
    unfold w841399
    positivity
  have key : ∀ w076845 : ℝ, w076845 ≤ max (max C₁ C₂) (max C₃ C₄) →
      sc.T ^ w076845 ≤ (q' : ℝ) ∧ w841399 h * w288658 β r * (w076845 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) +
          w076845 * Real.sqrt (w021946 β r + 1) * (o + 1)) + 2 ≤ R₀ ∧
        w076845 * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ := by
    intro w076845 w690237
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w690237 hA) hB
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right w690237 (Nat.cast_nonneg (w288658 β r))) hA) hB
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le w857782 w690237) w097701, le_trans ?_ hR₀, le_trans ?_ hS₁⟩
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w690237 (Real.sqrt_nonneg (w021946 β r + 1)))
      (by linarith [w907243.w690389] : (0 : ℝ) ≤ o + 1)
    · linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha]
    · exact h3
  have k₁ := key C₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have k₂ := key C₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have k₃ := key C₃ (le_trans (le_max_left _ _) (le_max_right _ _))
  have k₄ := key C₄ (le_trans (le_max_right _ _) (le_max_right _ _))
  have w234943 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) w907243.env.w935568
  have w148024 : (sc.T : ℝ) ^ c₄ ≤ sc.T ^ (max c₂ (max c₃ c₄)) :=
    pow_le_pow_right₀ w857782 (le_trans (le_max_right c₃ c₄) (le_max_right c₂ _))
  have w103951 : 4 ^ w021946 β r * sc.T ^ c₄ * (q₂ : ℝ) ≤ q₁ := le_trans (by gcongr) hq₂
  exact ⟨h₁ hN hT w234943 s hq k₁.1 w106278 hz w922698 k₁.2.1 w939802 k₁.2.2 hD w221876 w907243.w690389,
    w036501 hN.h_pos hN.w879364 R₀ _ w641307,
    h₂ hN hT s hq k₂.1 w106278 hz w922698 k₂.2.1 w939802 k₂.2.2 hD (w907243.mono (le_max_left _ _)) w315701,
    fun w806686 w166180 => h₃ (ε := ε) hN hT s hq k₃.1 w106278 hz w806686 w922698 k₃.2.1 w939802 k₃.2.2 hD
      (w907243.mono (le_trans (le_max_left _ _) (le_max_right _ _))) w166180,
    h₄ hN hT s hq k₄.1 w106278 hz w922698 k₄.2.1 w939802 k₄.2.2 hD
      (w907243.mono (le_trans (le_max_right _ _) (le_max_right _ _))) w100591 w103951 w271792 w641307 w112554⟩

end w920300.v468098
