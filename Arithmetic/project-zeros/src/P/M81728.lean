module
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M20548
public import P.M35918
public import P.M07607
public import P.M40270
public import P.M79288
public import P.M20950

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w926758 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ cp : ℝ, 0 < cp →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N₀ κ : ℕ) (E ρ o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → 1 ≤ x → sc.n = n → v274379 c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → w875043 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) → ((N₀ * κ : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side →
    side * Real.log 2 ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side →
    η ≤ (side * Real.log 2) ^ (-3 : ℝ) → 0 ≤ E →
    ((N₀ * κ : ℕ) : ℝ) * (h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) +
      h * (Fintype.card Λ * (m + 1)) * E) ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    w996456 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (w908784 w sc h η ((w761229 m r Λ × Fin N₀) × Fin κ) (fun α => w285698 f α.1.1) (2 ^ side)
      (h * (∑ α : (w761229 m r Λ × Fin N₀) × Fin κ, w189047.wt (w189047.w225257 (w285698 f α.1.1)) η m 0 (w355499 η)) *
          (side * Real.log 2) +
        h * Fintype.card ((w761229 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε)
      (Θ ^ C * ((N₀ * κ : ℕ) : ℝ)) (w555039 N₀ κ sc.T o) (C * ε + w648824.v670591 sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + w648824.v670591 sc 9)) := by
  obtain ⟨w269188, hK⟩ := w920300.v599355.w351338 hH
  refine ⟨w269188, fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK2⟩ := hK cp hcp
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨c₁, w053404⟩ := hK2 ce hce
  refine ⟨max c₁ 1, fun c hc => ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N₀ κ E ρ o ε U δ hs hx hn hS w013583 w715860 hrm hmn hW hf w854617 w690640
    he w907711 hY hη hE w557973 hρ hε0 w316566 w116903 w122121 hδ w721042 w315701 w656390
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have w780043 : (c₁ : ℝ) ≤ c := by exact_mod_cast hc1
  have hcone : 1 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨w879478, w112154, -, -, -⟩ := w831346 hs hS hcone
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w879478
  have w420040 : (1 : ℝ) ≤ h := le_trans w857782 w112154
  have w767044 : (0 : ℝ) ≤ h := le_trans zero_le_one w420040
  have w646872 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.ge
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w461382 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg w646872
  have hs₁ := w920300.v468098.v426013.w924820 hx hc1 hs
  have hS₁ := w458606 hS hc1 le_rfl ((pow_le_pow_right₀ w650868 hc1).trans hS.pow_le) hS.names
  have w531534 : (c₁ : ℝ) * Real.log (h * sc.T) ≤ n := le_trans (mul_le_mul_of_nonneg_right w780043 w461382) w013583
  have w019538 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₁ ≤ 2 ^ side :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w646872 hc1)
      (pow_nonneg (le_trans zero_le_one (w810841 hs)) _)) hY
  have w378353 : (((N₀ * κ : ℕ) : ℝ)) * w330231 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (w920300.v599355.w513008.w106499 f E w767044 hS.w910063 hS.w536597 he)
      (Nat.cast_nonneg _)) w557973
  obtain ⟨S⟩ := w053404 Θ B x w sc h η n m r Λ f e₀ side (N₀ * κ) E ρ o ε U δ hs₁ hn hS₁ w531534 w715860 hrm hmn hW hf
    w854617 w690640 he w907711 w019538 hη hE w378353 hρ hε0 w316566 w116903 w122121 hδ w721042 w315701 w656390
  let e : (w761229 m r Λ × Fin N₀) × Fin κ ≃ w761229 m r Λ × Fin (N₀ * κ) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  obtain ⟨S'⟩ := w739020 e S
  have hsum : ∑ α : (w761229 m r Λ × Fin N₀) × Fin κ, w189047.wt (w189047.w225257 (w285698 f α.1.1)) η m 0 (w355499 η) =
      ∑ β : w761229 m r Λ × Fin (N₀ * κ), w189047.wt (w189047.w225257 (w285698 f β.1)) η m 0 (w355499 η) :=
    Equiv.sum_comp e (fun β : w761229 m r Λ × Fin (N₀ * κ) => w189047.wt (w189047.w225257 (w285698 f β.1)) η m 0 (w355499 η))
  have hQ : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  have hcard : (Fintype.card ((w761229 m r Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (r + 1) * N₀ * κ := by
    simp only [Fintype.card_prod, Fintype.card_fin, w225010 m r Λ hrm]
    push_cast
    ring
  have w617538 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have hX : C₁ * h * Fintype.card (Λ × Fin (m + 1)) * ((N₀ * κ : ℕ) : ℝ) *
        (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * Fintype.card ((w761229 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε := by
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    have hrhs : h * Fintype.card ((w761229 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε =
        C * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
      rw [hcard]
      unfold X₁
      field_simp
    rw [hrhs, w617538]
    push_cast
    have hnn : 0 ≤ h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
      positivity
    calc _ = C₁ * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hnn
  have hR : Θ ^ C₁ * ((N₀ * κ : ℕ) : ℝ) ≤ Θ ^ C * ((N₀ * κ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le w650868 hC) (Nat.cast_nonneg _)
  have ho : Real.sqrt ((N₀ * κ : ℕ) : ℝ) * o + sc.T ^ (-(9 / 10 : ℝ)) ≤ w555039 N₀ κ sc.T o := by
    unfold w555039
    push_cast
    exact le_rfl
  have w936743 : C₁ * ε + w648824.v670591 sc 9 ≤ C * ε + w648824.v670591 sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hε0) le_rfl
  have w852606 : C₁ * δ + w648824.v670591 sc 9 ≤ C * δ + w648824.v670591 sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hδ) le_rfl
  have hU : U - side * Real.log 2 - c * Real.log sc.T ≤ U - side * Real.log 2 - c₁ * Real.log sc.T :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right w780043 w154330)
  exact w569966 S' (by rw [hsum]; first | exact add_le_add le_rfl hX | linarith [hX]) hR ho w936743 hU w852606

end w920300.v599355.w148757
