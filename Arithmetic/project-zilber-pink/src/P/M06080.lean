module
public import P.M09036
public import P.M71675
public import P.M22455
public import P.M19182
public import P.M29208
public import P.M45971
public import P.M82165
public import P.M22348
public import P.M10906
public import P.M35570
public import P.M50072
public import P.M33990
public import P.M33164
public import P.M18102
public import P.M68529
public import P.M59124
public import P.M00621

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v169393 (hH : w416668 L) (hR : w327258 L) : ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519),
    w.w451918 c sc g →
    ∀ (p₀ : v921748 L), ((p₀.1.P : ℕ) ∈ w883580.w844987 L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 →
    ∀ (C : v887503 g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N₀ * u)] (J : w.w464112 sc (N₀ * u) fun τ' => (C.S R τ').w321324) (X : w131897 → w778835 w.D (N₀ * u)),
      w369767 X →
      w530770 (w.w713064 J X) (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 X o)) ≤ 1 / sc.T := by
  obtain ⟨w929975, w748681⟩ := w883580.Field.w865716.w651903 hR
  obtain ⟨cS, hS⟩ := w421122 hH w929975
  refine ⟨max cS 8, ?_⟩
  intro w sc g w080981 p₀ hp₀ w474728 R τ₀ τ₁ w201026 C N₀ u hN₀ hcop hu hM w463900 _ J X hX
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have he : sc.e ≤ (sc.T ^ 8)⁻¹ :=
    w080981.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (le_max_right _ _)))
  have hq₀ : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast p₀.1.P.2.one_lt.le
  have w462571 : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) :=
    Real.one_le_rpow hq₀ (by positivity)
  have w850548 : (100 : ℝ) ≤ (u : ℝ) := by
    have w376869 : sc.T ≤ sc.T ^ max cS 8 := le_self_pow₀ w857782 (by omega)
    nlinarith
  have w882835 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have w930498 : (3 : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by push_cast; nlinarith
  have w260099 : 1 ≤ Real.log ((N₀ * u : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans w930498
  have w811978 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = (Fintype.card w.D : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.v072991 1)]
  have hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [w811978]
    exact le_trans (le_mul_of_one_le_right (by positivity) w260099) w463900
  have w512847 : Loc fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 X o) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun x y h => congrArg (fun t => w909024 (w.v072991 1) N₀ (w136914 (w.v072991 1) t)) (hI h)⟩
  haveI : NeZero N₀ := ⟨by omega⟩
  have w587115 : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by positivity)) w463900
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    push_cast; nlinarith
  have hcard : Real.log (Fintype.card (w778835 w.D N₀)) ≤ sc.T := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact w587115
  rcases Nat.eq_zero_or_pos R with w221876 | w157310
  · subst w221876
    have hz : ∀ τ', (C.S 0 τ').w321324 = 0 := by
      intro τ'
      funext m μ
      simp [v088177.w321324, C.w559472]
    exact w959298.w744909 w J hz hX _ w512847 hcard he hd
  · have w449593 : w.w451918 cS sc g := w178017.w451918.mono w (le_max_left _ _) w080981
    have w625383 : sc.T ^ cS * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w857782 (le_max_left _ _)) (by positivity)) hu
    have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w080981.2.1.2.2.1
    have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
    have w597482 : 0 ≤ sc.Y := by linarith [(w883580.w816080.w722368 sc).1]
    have w247499 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg w597482 _)) hM
    obtain ⟨sc', G, w875819, G₀, e₀, ε₀, κ, w611616, w473444, w318535, hq, w646646, w944241, hA, hT', hN1, hN2, hβ, w681963, w336326, hκ,
      w490110, w969082, hω, hn, hlo, hY, w414016, hee, w633919, w632879, w046396, hnorm, w530222, J', hJ'⟩ :=
      hS w sc g w449593 p₀ hp₀ w474728 R τ₀ τ₁ w201026 w157310 C N₀ u hN₀ hcop w625383 w247499 w463900
    have w370961 : ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) ≤ ((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T) := by
      rw [hq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le w404670 w414016
      linarith
    let C' : v887503 g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T)) :=
      { S := C.S
        l := C.l
        Lw := C.Lw
        w514851 := C.w514851
        w079639 := by rw [hn]; exact C.w079639
        w559472 := C.w559472
        w599225 := by rw [w875819]; exact fun r hr => (C.w599225 r hr).trans w370961
        w239707 := by rw [w875819]; exact C.w239707
        w875135 := by rw [w875819]; exact C.w875135 }
    have w627120 : Nat.Coprime N₀ (G.q₀ : ℕ) := by rw [hq]; exact hcop
    have w794724 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w931902 : (0 : ℝ) < ((N₀ * u : ℕ) : ℝ) := by linarith
    have w043610 : (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log w794724 (by exact_mod_cast w646646)) (by positivity)) w463900
    have w619423 := G.w058114 (Nat.zero_le G.n)
    have w966046 : w369767 fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o) := G.w792467 (Nat.zero_le G.n)
    have w019127 : Loc fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o) := by
      obtain ⟨I, hI⟩ := w966046.1
      refine ⟨I, fun x y h => ?_⟩
      have e := congrArg (w136914 (w.v072991 1)) (hI h)
      have hx := congrFun w619423 x
      have hy := congrFun w619423 y
      beta_reduce at hx hy e
      rw [hx, hy] at e
      show w909024 (w.v072991 1) N₀ (G.w641148 0 x) = w909024 (w.v072991 1) N₀ (G.w641148 0 y)
      rw [e]
    have w952329 : H (fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o)) ≤ sc.T := (w883580.w340130 w019127).trans hcard
    have w842435 : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
        -κ ≤ w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
          ((w473444 (G.n - k) k τ').Y fun o => w909024 (w.v072991 1) (G.M k) (G.w641148 k o)) :=
      fun k _ hk τ' => w530222 _ _ w019127 w952329 _ _ _ _ (G.w792467 hk.le)
    have w552858 := w748681 w sc sc' g p₀ τ₀ τ₁ G C' G₀ e₀ ε₀ w318535 hT' hN1 hN2 hβ w681963 (w875819 ▸ w157310) w043610 w611616 w473444 hnorm
      N₀ w627120 w587115 hA κ w336326 hκ w842435
    have w753010 : 0 ≤ sc'.τ := sc'.w282656.le
    have w171581 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((N₀ * u : ℕ) : ℝ) :=
      w046396.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast w646646) w753010)
    choose J₁ hJ₁ using fun τ' => w178017.w514595.v746314 w (J τ') hω hn hlo hY w414016 hee w633919 w632879 w171581
    obtain ⟨X', hX', hpr⟩ := w074155 (w.v072991 1) w646646 X hX
    have hρ : v780494 (fun o => w.w623945 1 X o ≠ w.w623945 1 X' o) ≤ sc'.τ / 4 :=
      hpr.trans ((div_le_iff₀ w931902).2 w944241)
    have hc : w.w809109 ≤ sc'.T := by
      have w754179 := w080981.2.2.2
      rcases le_or_gt w.w809109 1 with h | h
      · linarith
      · have : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ h.le (by norm_num)
        linarith
    have w592256 := w653830 w J₁ J' hc w646646 hX hX' hρ le_rfl (fun t => w909024 (w.v072991 1) N₀ t)
      (hcard.trans w414016)
    have w399197 := w231883.w287607 w J' hX' w966046 (fun x => w909024 (w.v072991 1) N₀ (w136914 (w.v072991 1) x))
    have hF0 : w851296 w.W ((fun x => w909024 (w.v072991 1) N₀ (w136914 (w.v072991 1) x)) ∘ fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) =
        w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o) := by
      congr 1
      funext o
      have hx := congrFun w619423 o
      beta_reduce at hx
      show w909024 (w.v072991 1) N₀ (w136914 (w.v072991 1) (w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o))) = _
      rw [hx]
    have w430291 : w.w713064 J' (fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) =
        w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o) := by
      unfold w178017.w713064
      simp only [hJ']
    have hm1 : w.w713064 J₁ X = w.w713064 J X := by
      unfold w178017.w713064
      simp only [hJ₁]
    have h1 : w530770 (w.w713064 J' X') (w851296 w.W ((fun t => w909024 (w.v072991 1) N₀ t) ∘ w.w623945 1 X')) ≤ 1 / (2 * sc.T) := by
      have e1 : w530770 (w.w713064 J' X') (w851296 w.W ((fun t => w909024 (w.v072991 1) N₀ t) ∘ w.w623945 1 X')) =
          w530770 (w.w713064 J' X') (w851296 w.W ((fun x => w909024 (w.v072991 1) N₀ (w136914 (w.v072991 1) x)) ∘ X')) := rfl
      rw [e1, w399197, hF0, w430291, w044525]
      exact w552858
    have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
      rw [← w811978]
      exact_mod_cast Fintype.card_pos (α := L ≃ₐ[ℚ] L)
    have h2 : 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) := by
      have hx : 0 ≤ sc'.e * √sc'.T := mul_nonneg sc'.w126749.le (Real.sqrt_nonneg _)
      have w560937 : 40 * (Fintype.card w.D : ℝ) ≤ 100 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith only [w110546]
      calc 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T = (40 * (Fintype.card w.D : ℝ)) * (sc'.e * √sc'.T) := by
            ring
        _ ≤ (100 * (Fintype.card w.D : ℝ) ^ 2) * (sc'.e * √sc'.T) := mul_le_mul_of_nonneg_right w560937 hx
        _ = 100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T := by ring
        _ ≤ 1 / (4 * sc.T) := w490110
    have w251178 : 100 * sc.e * sc.T ≤ 1 := by
      have w376869 : sc.e * sc.T ^ 8 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h7 : (100 : ℝ) ≤ sc.T ^ 7 := w879478.trans (le_self_pow₀ w857782 (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (mul_nonneg sc.w126749.le w404670.le)
      linarith only [w376869, this]
    have w369559 : 100 * sc'.e * sc'.T ≤ 1 := by
      have w912261 : (100 : ℝ) ≤ sc'.T := sc'.w487912
      have h2' : sc'.e * sc'.T ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right w681963 (by positivity : (0 : ℝ) ≤ sc'.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have := mul_le_mul_of_nonneg_left w912261 (mul_nonneg sc'.w126749.le (by linarith : (0 : ℝ) ≤ sc'.T))
      linarith only [h2', this]
    have hn1 := w231883.w148319 w J hX
    have hn2 := w231883.w454824 w J J' hX hX' hn w251178 w369559
    have hsq : √sc.T ≤ sc.T :=
      (Real.sqrt_le_sqrt (by nlinarith only [w857782] : sc.T ≤ sc.T ^ 2)).trans_eq (Real.sqrt_sq w404670.le)
    have w322517 : w225675 (w.w713064 J₁ X) + w225675 (w.w713064 J' X') ≤ 5 * sc.T ^ 2 := by
      rw [hm1]
      have a1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) ≤ sc.T * (2 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) w404670.le
      have a2 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) ≤ sc.T * (3 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) w404670.le
      linarith only [hn1, hn2, a1, a2]
    have hf : w883580.w176568 (sc'.τ / 4) sc'.T ≤ 2 * (sc.T ^ 10)⁻¹ := by
      rw [hT']
      exact w231883.w445296 w879478 (by positivity) (by linarith)
    have h3 : 2 * w883580.w176568 (sc'.τ / 4) sc'.T * (w225675 (w.w713064 J₁ X) + w225675 (w.w713064 J' X')) ≤ 1 / (4 * sc.T) := by
      have w029106 : 0 ≤ w883580.w176568 (sc'.τ / 4) sc'.T := Real.sqrt_nonneg _
      have hs0 : 0 ≤ w225675 (w.w713064 J₁ X) + w225675 (w.w713064 J' X') := add_nonneg (w603083 _) (w603083 _)
      have w747348 : 2 * w883580.w176568 (sc'.τ / 4) sc'.T * (w225675 (w.w713064 J₁ X) + w225675 (w.w713064 J' X')) ≤
          2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) :=
        mul_le_mul (by linarith) w322517 hs0 (by positivity)
      have h7 : (80 : ℝ) ≤ sc.T ^ 7 := by linarith [le_self_pow₀ w857782 (by norm_num : 7 ≠ 0)]
      have w583709 : 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) ≤ 1 / (4 * sc.T) := by
        rw [show 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) = 20 * sc.T ^ 2 / sc.T ^ 10 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h7 (pow_pos w404670 3).le
        linarith only [this]
      exact w747348.trans w583709
    have hsum : 1 / (2 * sc.T) + 1 / (4 * sc.T) + 1 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
    rw [← hm1]
    have w046262 : w530770 (w.w713064 J₁ X) (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 X o)) ≤
        w530770 (w.w713064 J' X') (w851296 w.W ((fun t => w909024 (w.v072991 1) N₀ t) ∘ w.w623945 1 X')) +
          40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T +
          2 * w883580.w176568 (sc'.τ / 4) sc'.T * (w225675 (w.w713064 J₁ X) + w225675 (w.w713064 J' X')) := w592256
    linarith

end w883580.Field.v690086
