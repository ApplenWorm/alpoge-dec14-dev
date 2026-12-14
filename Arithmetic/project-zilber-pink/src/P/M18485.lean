module
public import P.M97227
public import P.M25145
public import P.M72603
public import P.M81353
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w749488 :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478)
      (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w896872 K w340002 a Λ X pos ω W →
    ∀ (w628812 : w036615), w628812.Is (fun o α => W α o) → ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      w225675 (w628812.top (w.A.res p.1.P)) ≤ w465045 ^ 2 ∧ w225675 (w233149 w p X pos t) ≤ w465045 ∧
        100 * sc.e * (3 * w465045 ^ 3 + w465045 ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * w176568 (sc.τ / 4) sc.T) * (2 * w465045 ^ 3 + w465045 ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  refine ⟨1000, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG w628812 w739831 t ht
  have w533739 : (100 : ℝ) ≤ w465045 := K.w509209
  have w404670 : (0 : ℝ) < w465045 := by linarith
  have w992857 : (1 : ℝ) ≤ w465045 := by linarith
  have w971312 : sc.T = w465045 ^ 30 := K.T_eq
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hκ : (Fintype.card κ : ℝ) ≤ w465045 := K.card
  have he0 : 0 < sc.e := sc.w126749
  have he : sc.e ≤ (sc.T ^ 1000)⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := K.w654594.1.1.1
    have h2 : sc.T ^ 1000 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have w353514 : (100 : ℝ) ^ 26 ≤ w465045 ^ 26 := pow_le_pow_left₀ (by norm_num) w533739 26
  have hx : 400 * w465045 ^ 4 ≤ sc.T := by
    rw [w971312]
    have h4 : 0 ≤ w465045 ^ 4 := by positivity
    have w347544 : (400 : ℝ) ≤ w465045 ^ 26 := le_trans (by norm_num) w353514
    calc 400 * w465045 ^ 4 ≤ w465045 ^ 26 * w465045 ^ 4 := mul_le_mul_of_nonneg_right w347544 h4
      _ = w465045 ^ 30 := by ring
  have h23 : w465045 ^ 2 ≤ w465045 ^ 3 := pow_le_pow_right₀ w992857 (by norm_num)
  have w341115 : w465045 ^ 3 ≤ w465045 ^ 4 := pow_le_pow_right₀ w992857 (by norm_num)
  have w982111 : sc.T ^ (-10 : ℤ) = (sc.T ^ 10)⁻¹ := by
    rw [zpow_neg]; norm_cast
  have w836543 : (sc.T ^ 1000)⁻¹ * sc.T ≤ (sc.T ^ 10)⁻¹ := by
    have w429755 : (sc.T ^ 1000)⁻¹ * sc.T = (sc.T ^ 999)⁻¹ := by
      rw [show sc.T ^ 1000 = sc.T ^ 999 * sc.T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ w735590.ne',
        mul_one]
    rw [w429755]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have hk : Setoid.ker (fun o α => W α o) = w628812.v910903 := w739831
  have htop : w628812.top (w.A.res p.1.P) = w851296 (w.A.res p.1.P) (fun o α => W α o) := by
    rw [w036615.top, w851296, hk]
  have hH : w225675 (w851296 (w.A.res p.1.P) (fun o α => W α o)) ^ 2 = H (fun o α => W α o) := w761826 w739831.v807956
  have hcard : Real.log (Fintype.card (κ → w778835 w.D ω)) =
      Fintype.card κ * (Fintype.card w.D * Real.log ω) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Real.log_pow]
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w735590]; exact w857782)
  have hτ1 : sc.τ ≤ 1 := by
    have hq : sc.e / sc.T ≤ 1 := by rw [div_le_one w735590]; linarith
    exact sc.w840497.trans (pow_le_one₀ (div_nonneg he0.le w735590.le) hq)
  have w409957 : (Fintype.card w.D : ℝ) * Real.log ω ≤ w465045 ∨ Fintype.card κ = 0 := by
    rcases isEmpty_or_nonempty κ with w347896 | ⟨⟨α⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · left
      have hs := hG.side α
      have hQ := (hG.w033691.2 (pos α)).2.2
      have w700684 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
      · rw [hd]; simp only [Nat.cast_zero, zero_mul]; exact w404670.le
      · have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
        have w307765 : (0 : ℝ) ≤ w340002 (pos α) := Nat.cast_nonneg _
        have w859099 : (ω : ℝ) ≤ w340002 (pos α) := by
          have w674330 := mul_le_mul_of_nonneg_right w110546 (show (0 : ℝ) ≤ ω by linarith)
          have w399631 := mul_le_mul_of_nonneg_right hτ1 w307765
          linarith
        calc (Fintype.card w.D : ℝ) * Real.log ω ≤ Fintype.card w.D * Real.log (w340002 (pos α)) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) w859099) (Nat.cast_nonneg _)
          _ ≤ w465045 := hQ
  have w650709 : w225675 (w628812.top (w.A.res p.1.P)) ^ 2 ≤ w465045 ^ 2 := by
    rw [htop, hH]
    refine (w883580.w340130 w739831.v807956).trans ?_
    rw [hcard]
    rcases w409957 with h | h
    · calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log ω) ≤ w465045 * w465045 :=
            mul_le_mul hκ h (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) w404670.le
        _ = w465045 ^ 2 := by ring
    · rw [h, Nat.cast_zero, zero_mul]; positivity
  have w143865 := w603083 (w628812.top (w.A.res p.1.P))
  have hTop : w225675 (w628812.top (w.A.res p.1.P)) ≤ w465045 := by nlinarith
  have hA2 := w758188.w851277 w p X hG.w297900 pos hG.inj t ht
  have hR := w758188.w549645 K
  have w451314 : w225675 (w233149 w p X pos t) ^ 2 ≤ w465045 ^ 2 := by
    refine hA2.trans ?_
    calc (Fintype.card κ : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ w465045 * w465045 :=
          mul_le_mul hκ hR (Real.log_natCast_nonneg _) w404670.le
      _ = w465045 ^ 2 := by ring
  have hm0 := w603083 (w233149 w p X pos t)
  have hA : w225675 (w233149 w p X pos t) ≤ w465045 := by nlinarith
  have hf : w176568 (sc.τ / 4) sc.T ≤ 2 * sc.e / sc.T :=
    w569581 w879478 he0 sc.w174030 (by linarith [sc.w282656]) (by linarith [sc.w840497, sc.w282656])
  have hf' : w176568 (sc.τ / 4) sc.T ≤ 2 * sc.e := hf.trans (div_le_self (by linarith) w857782)
  have w029106 : 0 ≤ w176568 (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  refine ⟨hTop.trans (by nlinarith), hA, ?_, ?_⟩
  · rw [w982111]
    calc 100 * sc.e * (3 * w465045 ^ 3 + w465045 ^ 2) ≤ sc.e * (400 * w465045 ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := w836543
  · rw [w982111]
    have a1 : (Fintype.card κ : ℝ) * (2 * w176568 (sc.τ / 4) sc.T) ≤ w465045 * (4 * sc.e) :=
      mul_le_mul hκ (by linarith) (by linarith) w404670.le
    calc (Fintype.card κ : ℝ) * (2 * w176568 (sc.τ / 4) sc.T) * (2 * w465045 ^ 3 + w465045 ^ 2)
        ≤ w465045 * (4 * sc.e) * (3 * w465045 ^ 3) :=
          mul_le_mul a1 (by linarith) (by positivity) (mul_nonneg w404670.le (by linarith))
      _ ≤ sc.e * (400 * w465045 ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := w836543

end w883580.Field.v690086.w993584.w198344
