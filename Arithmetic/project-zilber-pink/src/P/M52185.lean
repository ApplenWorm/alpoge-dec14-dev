import P.M06586
import P.M32523
import P.M14982

set_option autoImplicit false

noncomputable section
namespace w228282.B
open w439130.w611278 Matrix Complex w810138

theorem w973299 {g M : ℕ} (τ : w300491 g) (y : w613553 g → ℝ) (c : w529675 g M) : ‖v892529 M τ y c‖ =
    ‖w909634 0 τ (fun j => -(((c (.inr j) : ℕ) : ℝ) / M + y (.inr j)))
      fun j => ((((c (.inl j) : ℕ) : ℝ) / M + y (.inl j) : ℝ) : ℂ)‖ := by
  rw [v892529, w961206, w410411, w942377, norm_mul, add_zero, w023310]
  have : ∀ x : w613553 g → ℝ, (v799816 x ⬝ᵥ v452230 x / 2).im = 0 := fun x => by simp [v452230, v799816, dotProduct, im_sum]
  rw [this, mul_zero, neg_zero, Real.exp_zero, one_mul]
  rfl

theorem w751155 : w687506 := by
  intro g c hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨D, hD, w058356⟩ : ∃ D : ℕ, 0 < D ∧ 1 / (D : ℝ) ≤ c := ⟨n + 1, n.succ_pos, by push_cast; exact hn.le⟩
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨C₀, hC₀⟩ := w173174 (g := g) 0 hc
  refine ⟨1 + 4 * g * D ^ 2 + 4 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 2, by positivity, fun M hM hd => ?_⟩
  have hR := w468601 (g := g) hD (Nat.le_of_dvd hM hd)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 ≤ Real.pi * (g * D) := by positivity
  refine ⟨max C₀ (Real.pi * (g * D) + 1), lt_max_of_lt_right (by positivity), fun τ ⟨hτ, r1, r2, w080042, _⟩ y => ⟨?_, ?_⟩⟩
  · have hY : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (r1 i)
    have w095221 : ∀ i j, 1 / (D : ℝ) * |(τ i j).im| ≤ (τ i i).im := fun i j =>
      (mul_le_mul_of_nonneg_right w058356 (abs_nonneg _)).trans (r2 i j)
    choose a p hk using fun j => w052580.w463359 hM ⌊-(M * y (.inr j))⌋
    let u : Fin g → ℝ := fun j => -y (.inr j) - (⌊-(M * y (.inr j))⌋ : ℝ) / M
    have hu : ∀ j, |(M : ℝ) * u j| ≤ 1 := fun j => by
      have e : (M : ℝ) * u j = Int.fract (-(M * y (.inr j))) := by simp only [u, Int.fract]; field_simp
      rw [e, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
    have hu' : ∀ j, |u j| ≤ 1 := fun j => by
      have := hu j
      rw [abs_mul, abs_of_nonneg (by linarith)] at this
      nlinarith [abs_nonneg (u j)]
    have h1 := hR τ ⟨hτ, fun x => (mul_le_mul_of_nonneg_right w058356
      (Finset.sum_nonneg fun i _ => mul_nonneg (hY i) (sq_nonneg _))).trans (w080042 x), fun j => w058356.trans (r1 j), w095221⟩
      u (fun j => y (.inl j)) hu
    have h2 : ‖w844450 0 M τ u fun j => (y (.inl j) : ℂ)‖ ≤ ‖v892529 M τ y‖ := by
      rw [w014514 0 hM hτ, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        inv_mul_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖v892529 M τ y‖ fun b _ => ?_).trans (by simp))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (v892529 M τ y) (Sum.elim b a))
      have e1 : (fun j => -((((Sum.elim b a : w529675 g M) (.inr j) : ℕ) : ℝ) / M + y (.inr j))) = fun j => u j + p j := by
        funext j
        have : (⌊-(M * y (.inr j))⌋ : ℝ) = (a j : ℕ) + M * p j := by exact_mod_cast hk j
        simp only [u, this, Sum.elim_inr]
        field_simp; ring
      have e2 : ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M))‖ = 1 := by
        have := w845024 (-∑ j, u j * ((b j : ℕ) : ℝ) / M)
        rw [ex] at this
        push_cast at this
        rwa [mul_neg] at this
      rw [w973299, e1, w522821, norm_mul, e2, one_mul]
      congr 2
      funext j
      simp [add_comm]
    have h3 : ‖w745677 τ 0 u‖ = Real.exp (-(Real.pi * ∑ i, ∑ j, u i * ((τ i j).im * u j))) := by
      have : ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)).im = ∑ i, ∑ j, u i * ((τ i j).im * u j) := by
        simp [dotProduct, mulVec, im_sum, Finset.mul_sum]
      rw [w745677, norm_exp, ← this]
      simp
    have h4 : ∑ i, ∑ j, u i * ((τ i j).im * u j) ≤ g * D * w893002 τ := by
      rw [w893002, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (Finset.sum_le_card_nsmul _ _ (D * (τ i i).im) fun j _ => ?_).trans
        (by simp [mul_assoc])
      have k := w095221 i j
      rw [one_div, inv_mul_le_iff₀ hD'] at k
      refine (le_abs_self _).trans (le_trans ?_ k)
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (hu' i)).trans (mul_le_of_le_one_right (abs_nonneg _) (hu' j))
    have ht : 0 ≤ w893002 τ := Finset.sum_nonneg fun i _ => hY i
    refine le_trans ?_ (h1.trans h2)
    have h5 := le_max_right C₀ (Real.pi * (g * D) + 1)
    generalize max C₀ (Real.pi * (g * D) + 1) = C at h5 ⊢
    have w911673 : Real.exp (-(C * (1 + w893002 τ))) ≤ ‖w745677 τ 0 u‖ * Real.exp (-1) := by
      rw [h3, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le, mul_le_mul_of_nonneg_right h5 ht]
    nlinarith [Real.exp_neg_one_lt_d9, norm_nonneg (w745677 τ 0 u)]
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by positivity))).2 fun k => ?_
    rw [w973299]
    exact (hC₀ τ ⟨hτ, w080042, r1, r2⟩ _ _).trans (le_max_left _ _)

theorem w531677 (hB : w006228) (hR : w883958) (hA : v191352) (h7 : w526792) (hG : w496287) (hL : w687506) : w101002 := by
  intro g
  obtain ⟨c, hc, w418967⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, w815496⟩ := hA g c hc
  refine w143928.mono (w143928.v873474 (hB g c' h1) (w143928.v873474 (hL g c' h1) (hG g))) fun M hM ⟨⟨h4, 𝒯, hb⟩, hl, hg⟩ => ?_
  exact ⟨c', 𝒯, ⟨hM, h4, c, c', η, h1, h2, h3, w418967, w815496, hb⟩,
    ⟨h1, fun τ hτ => (w418967 τ hτ).imp fun γ h => (h7 g).2.1 c c' _ h1 h2 h⟩, hb, hl, hg⟩

end w228282.B
