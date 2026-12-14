module
public import P.M64671
import P.M34954
import P.M04893
import P.M30108
import P.M98421
import P.M44868
import P.M60992
import P.M31533

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {ω : v052466} {n : ℕ} {T w139207 w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L}
  {cN : Fin k → ℤ} {D : w904492.v999155 w.W.M k}

open Classical in
theorem w426456 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D)
    (h3 : 3 * τ ≤ w453407) (u : 𝓞 L)
    (hu : ∀ v, w501155 • u ≠ ((cN v : ℤ) : 𝓞 L)) (w070823 : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (w038255 : 1 ≤ t) (ht : t ≤ w139207) {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w512847 : w369767 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : v780494 (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ w453407 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (w257781 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, w704569 (V (some γ)) Z) :
    ∃ y : w.W.M.F, w327685 y (w280600 w139207 T) ∧ dist y (t.toNNReal • w851296 w.W Z) ≤ 3 ∧
      k * w609311 n b j w501155 A₀ t - 2 * w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.v565840.w625229 (toF (w025540 (w501155 • u))) y (w280600 w139207 T) := by
  have hT := hI.hT
  have hk := hI.hk
  have w342570 := hI.w342570
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w404670 : (0 : ℝ) < T := by linarith only [hT]
  have hR1 : 1 ≤ R := by nlinarith only [hI.w065041, sq_nonneg (w139207 * T)]
  have hB0 : 0 ≤ B := le_trans (w.w488754 (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have w515693 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have w214987 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w643909 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, w515693, w214987]
  have w523757 : w357961.w080701.H Z ≤ 2 * T := by
    rw [w512847.H]
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · have h1 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h0
      calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log h1 hΘ
        _ = 2 * T := Real.log_exp _
  have w344415 : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith only [hT])
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith only [w344415, hs0, hT]
  have w941848 : √(2 * T) ≤ T := by nlinarith only [w344415, hs0, hT]
  have w837062 : w357961.w080701.H Z ≤ √(2 * T) ^ 2 := by rw [w344415]; exact w523757
  have w473607 : 0 < √(2 * T) * t := by positivity
  have w463900 : Real.log (√(2 * T) * t) ≤ √(2 * T) * t - 1 := Real.log_le_sub_one_of_pos w473607
  have hceil : w139207 ^ 2 * T ^ 2 ≤ (w280600 w139207 T : ℝ) := Nat.le_ceil _
  have w349685 : (w280600 w139207 T : ℝ) ≤ R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ w139207 ^ 2 * T ^ 2 by positivity)
    unfold w280600
    linarith only [this, hI.w065041]
  have hR₀ : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) + 3 ≤ (w280600 w139207 T : ℝ) := by
    have h1 : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) ≤ t * 20 * √(2 * T) * (√(2 * T) * t) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [w463900])
      positivity
    have h2 : t * 20 * √(2 * T) * (√(2 * T) * t) = 40 * t ^ 2 * T := by nlinarith only [w344415]
    have h3 : t ^ 2 ≤ w139207 ^ 2 := by nlinarith only [ht, w038255]
    have h4 : 40 * w139207 ^ 2 * T + 3 ≤ w139207 ^ 2 * T ^ 2 := by
      have w414016 : 40 * T + 1 ≤ T ^ 2 := by nlinarith only [hT]
      have w347809 : 3 ≤ w139207 ^ 2 := by nlinarith only [w342570]
      have := mul_le_mul_of_nonneg_left w414016 (sq_nonneg w139207)
      nlinarith only [this, w347809]
    nlinarith only [h1, h2, h3, h4, hceil, hT]
  obtain ⟨y, hyf, hyI, hyh, w590547, -, w883883⟩ := w729544 w w512847.1 hσ w837062 w038255 hR₀
  have w278208 : w.v319926 y ≤ R := by
    have w966046 : 0 ≤ t * √(2 * T) + t + 1 := by positivity
    have h1 : w.w809109 * (t * √(2 * T) + t + 1) ≤ T * (t * √(2 * T) + t + 1) :=
      mul_le_mul_of_nonneg_right hI.w916902 w966046
    have h2 : t * √(2 * T) ≤ w139207 * T := mul_le_mul ht w941848 hs0 (by linarith only [w342570])
    have h3 : T * (t * √(2 * T) + t + 1) ≤ T * (w139207 * T + w139207 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, ht]) w404670.le
    have h4 : T * (w139207 * T + w139207 + 1) ≤ w139207 ^ 2 * T ^ 2 := by
      have w348898 : 0 ≤ w139207 * T := by nlinarith only [hT, w342570]
      have ha := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ w139207 by linarith only [w342570]) w348898
      have hb : w139207 ≤ w139207 * T := by nlinarith only [hT, w342570]
      have hc : 1 ≤ w139207 * T := by nlinarith only [hT, w342570]
      have w799314 : w139207 * T + w139207 + 1 ≤ w139207 ^ 2 * T := by nlinarith only [ha, hb, hc]
      have := mul_le_mul_of_nonneg_left w799314 w404670.le
      nlinarith only [this]
    linarith only [hyh, h1, h3, h4, hI.w065041]
  have w115161 := w019716.w871783 w501155 u
  obtain ⟨E₁, w101753, hlast, hz, w666257, w147078, w428503, w647923⟩ := w019716.w910135 w cN D hI.hg hI.hfin hT hk hR1 hB0
    hI.hR hI.hD hI.w463900 hI.w916902 w643909 hI.hΛ (w501155 • u) hu (by rw [w115161]; exact w070823) y hyf hyI w349685 w278208
  have w396891 : ∀ v, Real.log (1 + NumberField.house (((w501155 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    intro v
    have w767044 := NumberField.house_nonneg ((u : L))
    have hc0 : 0 ≤ |(cN v : ℝ)| := abs_nonneg _
    have hle : NumberField.house (((w501155 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        NumberField.house (u : L) + |(cN v : ℝ)| := by
      have e : (((w501155 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((w501155 • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans (le_of_eq ?_)
      rw [w115161, NumberField.house_intCast]
      push_cast
      rw [abs_neg]
    have hpos : 0 < 1 + NumberField.house (((w501155 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) := by
      have := NumberField.house_nonneg (((w501155 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)
      linarith only [this]
    have h1 : 1 + NumberField.house (((w501155 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        (1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|) := by nlinarith only [hle, w767044, hc0]
    calc Real.log (1 + NumberField.house (((w501155 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
        ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) := Real.log_le_log hpos h1
      _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * T ^ 2 := by linarith only [w070823, hI.w463900 v]
  have hcol := ω.w600634 (Finset.univ : Finset (Fin k))
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ =>
      w817294 w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (w396891 v)
  have w937145 := ω.w600634 (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.w833458 v
  have w354095 : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have w110641 : 500 ≤ X := by rw [hX]; nlinarith only [w532320, hS]
    have w018205 : T ≤ X := by rw [hX]; nlinarith only [w532320, hS, hR1, hB0, hT]
    have w012985 : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [w532320, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.w077387]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have w944431 : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [w018205, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [w643909, w018205]
      have hB : 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) ≤ 2 * X * (3 * X ^ 2) :=
        mul_le_mul hA w944431 (by positivity) (by positivity)
      exact mul_le_mul w012985 hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have w574061 : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, w574061, w110641]
    linarith only [h1, h2, hΛ]
  have w531659 : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * w250505 w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, w647923, h0, w354095]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, w647923, h0, w354095]
  obtain ⟨P, w572634, ⟨⟨hinj, w580464⟩, w071713⟩, w071020⟩ :=
    v052466.w953472.exists ω (v052466.w953472.v873474 ω (v052466.w953472.v873474 ω (v052466.w953472.v873474 ω hI.w968356 w937145) hcol)
      (w883580.Field.v690086.w232938 w ω hI.hω E₁).2) w531659
  obtain ⟨w730869, w515585⟩ := hI.w058702 P w572634
  have w446405 : 0 ≤ e₁ := le_trans dist_nonneg (w580464 ⟨0, by omega⟩ (Finset.mem_univ _) w730869 w515585)
  have w169087 := w019716.w523516 hI h3 w572634 w730869 w515585 hinj (fun v => w580464 v (Finset.mem_univ _) w730869 w515585) u
    (fun v => w071713 v (Finset.mem_univ _)) w038255 ht Z w512847 hΘ κ hκ A₀ w257781 hA E₁ w101753 hlast hz
    (by rw [w147078]; exact w883883 P (hI.hω w572634)) w071020
  have w090448 : ∀ v : Fin k, E₁.g v.castSucc = D.g v := fun v => by rw [E₁.cast, w101753, hI.hg]
  have hnc := w883580.w886880 D E₁.tov999155 w090448 hz w666257 (p := ((0 : L), (1 : L))) (by simp)
  have hgl : E₁.g (Fin.last k) = toF (w025540 (w501155 • u)) := by rw [E₁.cast, hlast]
  rw [hgl, w147078, w428503] at hnc
  have hny : w225675 y ≤ 3 + w139207 * √(2 * T) := by
    have hF0 : 0 ≤ w225675 (w851296 w.W Z) := w903466.w603083 _
    have hF : w225675 (w851296 w.W Z) ^ 2 = w357961.w080701.H Z := w761826 w512847.1
    have hFs : w225675 (w851296 w.W Z) ≤ √(2 * T) := by
      rw [← Real.sqrt_sq hF0]
      exact Real.sqrt_le_sqrt (by rw [hF]; exact w523757)
    have w846707 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith only [w038255])
    have hn : w225675 (t.toNNReal • w851296 w.W Z) ≤ w139207 * √(2 * T) := by
      rw [w903466.w889675, w846707]
      exact mul_le_mul ht hFs hF0 (by linarith only [w342570])
    have w631905 := dist_triangle y (t.toNNReal • w851296 w.W Z) 0
    simp only [w225675] at w631905 hn ⊢
    linarith only [w631905, hn, w590547]
  have w083915 : 0 ≤ w225675 y := w903466.w603083 _
  have w989767 : w225675 y ^ 2 ≤ 18 + 4 * w139207 ^ 2 * T := by
    have h1 : w225675 y ^ 2 ≤ (3 + w139207 * √(2 * T)) ^ 2 := pow_le_pow_left₀ w083915 hny 2
    have h2 : (3 + w139207 * √(2 * T)) ^ 2 ≤ 2 * 9 + 2 * (w139207 ^ 2 * √(2 * T) ^ 2) := by
      nlinarith only [sq_nonneg (3 - w139207 * √(2 * T))]
    rw [w344415] at h2
    linarith only [h1, h2]
  have w404693 : 0 ≤ w400455 w139207 T w453407 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold w400455 w176568
    positivity
  have w939143 : 10 * w139207 ^ 2 * T + 1 ≤ w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold w522369
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [w446405]
      have : 0 ≤ w139207 := by linarith only [w342570]
      positivity
    linarith only [w404693, this]
  have w618193 : 10 ^ 6 ≤ w139207 ^ 2 * T := by nlinarith only [w342570, hT]
  have hD : w225675 ((E₁.h w.W.mass).v892529 ((0 : L), (1 : L))) ^ 2 = w225675 (E₁.tov999155.v565840.v892529 ((0 : L), (1 : L))) ^ 2 := rfl
  rw [← hD] at hnc
  have hA : (w225675 ((E₁.h w.W.mass).v892529 ((0 : L), (1 : L))) ^ 2 - w225675 (D.v565840.v892529 ((0 : L), (1 : L))) ^ 2) / 2 -
      w225675 y ^ 2 ≤ D.v565840.w625229 (toF (w025540 (w501155 • u))) y (w280600 w139207 T) := hnc
  have hG : 2 * k * w609311 n b j w501155 A₀ t - w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      w225675 ((E₁.h w.W.mass).v892529 ((0 : L), (1 : L))) ^ 2 - w225675 (D.v565840.v892529 ((0 : L), (1 : L))) ^ 2 := w169087
  refine ⟨y, hyI, w590547, ?_⟩
  linarith only [hG, hA, w989767, w939143, w618193]

end w883580.Field.v690086
