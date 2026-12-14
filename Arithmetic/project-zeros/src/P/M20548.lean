module

public import P.M45467
public import P.M52898
public import P.M00712
public import P.M52460
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w351338 (hH : w416668) : ∃ w269188 : ℕ, ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → sc.n = n → v274379 c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → w875043 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * w330231 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    w996456 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (w908784 w sc h η (w761229 m r Λ × Fin N) (fun α => w285698 f α.1) (2 ^ side)
      (h * (∑ α : w761229 m r Λ × Fin N, w189047.wt (w189047.w225257 (w285698 f α.1)) η m 0 (w355499 η)) *
          (side * Real.log 2) +
        C * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + w648824.v670591 sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + w648824.v670591 sc 9)) := by
  obtain ⟨w123429, hA⟩ := w134335.w234658 hH
  obtain ⟨w725714, hB⟩ := w134335.w666286 hH
  refine ⟨max w123429 w725714, fun cp hcp => ?_⟩
  obtain ⟨w450218, hCB, hB1⟩ := hB (3 / cp) (by positivity)
  refine ⟨w450218 + 2, by linarith, fun ce hce => ?_⟩
  obtain ⟨w929975, hA1⟩ := hA ce (le_trans (le_max_left _ _) hce)
  obtain ⟨w010438, w347809⟩ := hB1 ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max w929975 w010438) 1, ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ w978939 hn w962639 w621878 w313830 hrm hmn w685318 hfm hN1 hN2
    he0 w910240 hY hη hE w393929 hρ hε0 w316566 w116903 w122121 hδ w721042 w315701 w656390
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [w962639.ge]
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ w650868) w962639.pow_le
  have hh : 0 ≤ h := le_trans (pow_nonneg (by linarith) _) w978939.w712866
  have w061437 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ w650868) hN1
  have w812651 : (0 : ℝ) ≤ N := by linarith
  have w595136 : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
  have hM1 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty (w761229 m r Λ) :=
    ⟨⟨(Classical.arbitrary Λ, Fin.last m), by simp only [Fin.val_last]; omega⟩⟩
  have w497543 : v274379 (max (max w929975 w010438) 1) Θ sc h η (Fintype.card (w761229 m r Λ ⊕ w134335.w908730 m r Λ)) :=
    { w962639 with names := le_trans (by exact_mod_cast w134335.w506811 m r Λ) w962639.names }
  have w589834 : w875043 η (w134335.w154837 (m := m) (r := r) f) := by
    intro α k hk
    rcases α with a | i
    · refine w685318 a.1.1 k (fun h0 => hk ?_)
      show f a.1.1 k + (a.1.2 : ℕ) - m = 0
      have := a.1.2.is_le
      omega
    · refine w685318 i.1.1 k (fun h0 => hk ?_)
      show f i.1.1 k + (i.1.2 : ℕ) - m = 0
      have := i.1.2.is_le
      omega
  have w578199 : ∀ α k, w134335.w154837 (m := m) (r := r) f α k ≤ m := by
    intro α k
    rcases α with a | i
    · show f a.1.1 k + (a.1.2 : ℕ) - m ≤ m
      have := hfm a.1.1 k
      have := a.1.2.is_le
      omega
    · show f i.1.1 k + (i.1.2 : ℕ) - m ≤ m
      have := hfm i.1.1 k
      have := i.1.2.is_le
      omega
  obtain ⟨s, hs⟩ := hA1 (max (max w929975 w010438) 1) (le_trans (le_max_left _ _) (le_max_left _ _)) Θ B x w sc h η n m r Λ f e₀ side N E ρ o ε U δ
    w978939 hn w962639 w621878 hrm hmn w685318 hfm hN1 hN2 he0 w910240 hY hη hE w393929 hρ hε0 w316566 w116903 w122121 hδ w721042 w315701 w656390
  have w807147 : (N : ℝ) * (h / N) = h := by field_simp
  have hD0 : 0 ≤ w330231 h η m f (fun s => if s = 0 then e₀ else side) E + h / N :=
    add_nonneg (w134335.w473274 f _ hh w962639.w910063 hE) (div_nonneg hh w812651)
  have w132725 : (N : ℝ) * (w330231 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) ≤ h * sc.T / 2 := by
    have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by omega)) w962639.pow_le
    have : h * 4 ≤ h * sc.T := mul_le_mul_of_nonneg_left (by linarith [w962639.ge]) hh
    rw [mul_add, w807147]
    linarith
  obtain ⟨K⟩ := w347809 (max (max w929975 w010438) 1) (le_trans (le_max_right _ _) (le_max_left _ _)) Θ B x w sc h η n m (w761229 m r Λ) (w134335.w908730 m r Λ)
    (w134335.w154837 (m := m) (r := r) f) side N (w330231 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) o ε U δ
    w978939 hn w497543 w621878 hmn w589834 w578199 (w134335.w272788 hcp Λ w313830 hrm) hN1 hN2 w910240 hY hη hD0 w132725
    hε0 w316566 w116903 w122121 hδ w721042 w315701 s hs
  have w401818 : (∑ α : w761229 m r Λ × Fin N, w189047.wt (w189047.w225257 (w285698 f α.1)) η m 0 (w355499 η)) =
      N * ∑ α : w761229 m r Λ, w189047.wt (w189047.w225257 (w285698 f α)) η m 0 (w355499 η) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hsplit := w134335.w559618 (h := h) (η := η) (r := r) f e₀ side E hfm hrm
  have w220706 : (Fintype.card (w761229 m r Λ ⊕ w134335.w908730 m r Λ) : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
    exact_mod_cast w134335.w506811 m r Λ
  have w966046 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
    mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have w524183 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 w061437) hX1
  have f1 : h ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := le_mul_of_one_le_right hh w524183
  have f2 : (w450218 * h) * (Fintype.card (w761229 m r Λ ⊕ w134335.w908730 m r Λ) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) ≤
      (w450218 * h) * (Fintype.card (Λ × Fin (m + 1)) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg w812651 (by linarith))
    exact mul_le_mul_of_nonneg_left w220706 (mul_nonneg (by linarith) hh)
  have w207706 : 0 ≤ h * Fintype.card (Λ × Fin (m + 1)) * N * E :=
    mul_nonneg (mul_nonneg (mul_nonneg hh (by linarith)) w812651) hE
  have w816711 : 0 ≤ w450218 * (h * Fintype.card (Λ × Fin (m + 1)) * N * E) := mul_nonneg (by linarith) w207706
  have w337210 : 0 ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by linarith
  have hD : (N : ℝ) * (w330231 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) -
        N * h * (∑ i : w134335.w908730 m r Λ, w189047.wt (w189047.w225257 (w134335.w154837 (m := m) (r := r) f (Sum.inr i))) η m 0 (w355499 η)) *
          (side * Real.log 2) +
        w450218 * h * Fintype.card (w761229 m r Λ ⊕ w134335.w908730 m r Λ) * N *
          (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * (∑ α : w761229 m r Λ × Fin N, w189047.wt (w189047.w225257 (w285698 f α.1)) η m 0 (w355499 η)) *
          (side * Real.log 2) +
        (w450218 + 2) * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
    rw [w401818, hsplit]
    linarith [f1, f2, w207706, w816711, w337210, w807147]
  have hR : Θ ^ w450218 * N ≤ Θ ^ (w450218 + 2) * N :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)) w812651
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w536415 : (w010438 : ℝ) ≤ ((max (max w929975 w010438) 1 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_max_right w929975 w010438) (le_max_left _ 1)
  have hU' : U - side * Real.log 2 - ((max (max w929975 w010438) 1 : ℕ) : ℝ) * Real.log sc.T ≤
      U - side * Real.log 2 - w010438 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right w536415 w154330
    linarith
  obtain ⟨st', hy⟩ := v568754.mono hD hR le_rfl (by linarith : w450218 * ε + w648824.v670591 sc 9 ≤ (w450218 + 2) * ε + w648824.v670591 sc 9) K.st
  refine ⟨⟨st', ?_⟩⟩
  rw [hy]
  exact w920300.w502244.w004620 hU' (by linarith : w450218 * δ + w648824.v670591 sc 9 ≤ (w450218 + 2) * δ + w648824.v670591 sc 9) K.abv

end w920300.v599355
