module
public import P.M29175
public import P.M65263
public import P.M76730
public import P.M08736
public import P.M96174
public import P.M97316
public import P.M19741
public import P.M83982
public import P.M23598
public import P.M03037
public import P.M98091
public import P.M07785
public import P.M54562
public import P.M11882

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

set_option maxHeartbeats 800000 in
theorem w893449 : ∃ c : ℕ, ∀ (w : w178017) (ω : v052466) (S G L l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : w131897 → ZMod q₀) (Y : w131897 → ZMod q') (y : w.A.M.F)
    (f₀ : Nat.Primes → ℝ),
    w913560 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    w369767 (v908891 X Y) → IsRat w.d y R₀ B → R₀ ≤ 100 * L ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : w131897 → ZMod ((P : ℕ) ^ 1), w239044 (v918804 S) E (w136914 X) →
      dist (w.A.w420401 P y) (w.w173384 P (fun μ => f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : w131897 → ZMod ((P : ℕ) ^ 1), w369767 (v908891 E E₀) ∧
      ∀ v : ℕ, v < k → w239044 (v918804 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w136914 (v156606 X fun o => -(v : ℤ) * w136914 Y o))) →
    ∃ (u : w.A.M.F) (g : Nat.Primes → ℝ),
      IsRat w.d u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (w734125 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.w953472 (S ^ 9)⁻¹ fun P => ∀ E E₀ : w131897 → ZMod ((P : ℕ) ^ 1), w369767 (v908891 E E₀) →
        (∀ v : ℕ, v < k → w239044 (v918804 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (w136914 (v156606 X fun o => -(v : ℤ) * w136914 Y o))) →
        dist (w.A.w420401 P u) (w.w173384 P (fun μ => w734125 k f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E) ⊞₂
          w.w173384 P (fun μ => (f μ - w734125 k f μ) / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨40, ?_⟩
  intro w ω S G L l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hL2 hLc w702144 w011886 w917660 w667311 hfm hfl hfμ w596599 hPl w809222
    w394241 w146387 w119461 hB he hXY hy hR₀ hf₀ w565609 w530002 w286148
  have hS : 100 ≤ S := hreg.1
  have w903318 : S ^ 50 ≤ G := hreg.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hreg.2.2.2
  have w713276 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.w654244
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := w713276
  have w239942 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) w917660
  have w308160 : 0 < l := by linarith
  have w787851 : Real.log l ≤ L := by
    have h1 := hPl P₀ hP₀
    have h2 := w011886 P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log w308160 h3
    linarith
  have w578897 : 1 ≤ k := by omega
  have w942730 : (3 : ℝ) ≤ k := by exact_mod_cast w809222
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast w146387
  obtain ⟨z, N, w802131, hzint, hN, w305968, w201816, w775185⟩ := w746688 w.w727006 hy w239942
  set R : ℕ := N + 1 with w726349
  have w484762 : w904492.w327685 z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [w726349]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [w726349]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [w726349]
  have w551013 : (R : ℝ) ≤ 100 * l * L ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [w726349]
    nlinarith
  choose g w711106 w101366 using fun v : Fin k => w815632 hXY ((v : ℕ) : ℤ)
  have hfin : ∀ v, w.A.w152852 (g v • z) := fun v => by
    rw [w058570.v050755]; exact w802131.v481252 _
  have hint : ∀ v, w904492.w327685 (g v • z) R := fun v => by
    rw [w058570.v050755]; exact w357961.w075803.w352097.w028290 w484762 _
  set E := v645675.w220366 (fun v => g v • z) R hfin hint with w730890
  have w081051 : ∀ v, E.z v = g v • z := fun v => rfl
  have w109029 : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  have w120792 : ∀ v, E.R v = R := fun v => rfl
  have hH : E.H = k := rfl
  have w181890 : (E.w492462 : ℝ) = k * R := by
    simp [w904492.v999155.w492462, w120792]
  have hDz : ∀ v, w.d.D (E.z v) = w.d.D z := fun v => by
    rw [w081051, w058570.v050755, v622112.w316874 _ _ w802131]
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B) + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with w140021
  have hnb : ∀ p : ℤ × ℤ, ht p ≤ Real.log Q + Real.log k → w.d.w387067 2000 E p ≤ M₀ := by
    intro p hp
    unfold v622112.w387067
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, w181890, hH]
    have h1 : (k : ℝ) * w.d.D z ≤ k * (l * B) := mul_le_mul_of_nonneg_left w201816 (by positivity)
    have h3 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2000 * ((k : ℝ) * R + 1) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h4
    have := mul_le_mul_of_nonneg_left (show Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ht p ≤
      Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k by linarith) h3
    linarith
  have w890963 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have w071735 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have w505946 : ht ((Q : ℤ), 1) ≤ Real.log Q + Real.log k := by
    have : ht ((Q : ℤ), 1) = Real.log Q := by
      simp [ht, Int.natAbs_natCast, max_eq_left w146387]
    linarith
  have w986646 : ∀ v : Fin k, ht (-((v : ℕ) : ℤ), 1) ≤ Real.log Q + Real.log k := by
    intro v
    have h1 : ht (-((v : ℕ) : ℤ), 1) = Real.log (max (v : ℕ) 1 : ℕ) := by simp [ht]
    have h2 : ((max (v : ℕ) 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast max_le v.2.le w578897
    have h3 : (0 : ℝ) < (max (v : ℕ) 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log h3 h2
    linarith
  have w926297 := w613624 w ω E Q (hnb _ w505946) fun v => hnb _ (w986646 v)
  have w531659 : ((k : ℝ) + 1) * (4 * ((E.w492462 : ℝ) + 1) * M₀ / ω.Λ) ≤ (S ^ 9)⁻¹ := by
    rw [w181890]
    exact w374108 hS w903318 hΛ hLc hL2 (by linarith) w394241 hR1 w551013 w239942 w667311 hB hQR w119461
  have w024144 : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) w565609
  obtain ⟨P₁, hP₁, w053083, w119305⟩ := v052466.w953472.w348003 ω w926297 (by linarith) f₀ hf₀ w565609
  have w169464 : f₀ P₁ ≤ 2 * e := by
    refine le_trans w119305 ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (w250976.1 hXY).1.1
  have hY : Loc Y := (w250976.1 hXY).2.1.1
  have w455764 : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => w058440 hS hL2 hLc w917660 (hPl P hP) (w011886 P hP) w942730 w394241
  have hprime : ∀ P ∈ ω.S, (∀ E' : w904492.v999155 (w.A.res P).M k, E.w540751 P E' →
        dist (w.A.w420401 P ((E.h w.A.mass).v892529 (v385319 ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).v892529 (((Q : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.w420401 P ((E.h w.A.mass).v892529 (v385319 (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1) →
      ∀ {E₁ E₂ : w131897 → ZMod ((P : ℕ) ^ 1)}, w369767 (v908891 E₁ E₂) →
      (∀ v : ℕ, v < k → w239044 (v918804 S) (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
        (w136914 (v156606 X fun o => -(v : ℤ) * w136914 Y o))) →
      dist (w.A.w420401 P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.v892529 (v385319 ((Q : ℤ), 1))).w219048))
          (w.w173384 P (fun μ => w734125 k f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E₁) ⊞₂
            w.w173384 P (fun μ => (f μ - w734125 k f μ) / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E₂)) ≤ f₀ P + 4 / l ∧
        ∑ v, w530770 (E.z v) (E.v565840.v892529 (v385319 (-((v : ℕ) : ℤ), 1))) - w225675 (E.v892529 (v385319 ((Q : ℤ), 1))) ^ 2 ≤
          k * (2 * (∫ μ, (w734125 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
            20 * (k : ℝ) ^ 2 * (l * f₀ P + 4) * (l + l * f₀ P + 4) := by
    intro P hP w676923 E₁ E₂ hE w441161
    have w240261 := w455764 P hP
    exact w473238 w w809222 (by exact_mod_cast w240261.1) hfm w239942 hfl hfμ w596599 w240261.2.1 w240261.2.2.1 hX hY (hf₀ P)
      (w530002 P hP) w775185 g w711106 E w081051 w109029 w120792 w146387 w676923 hE w441161
  set F := E.v892529 (v385319 ((Q : ℤ), 1)) with w517647
  have hoff := v645675.w892685 E w109029 w146387
  have w549770 : w.A.w152852 F := v746865.w893040 E.tov999155 E.fin _
  have w736285 : w032032 F E.w492462 := Lift.w165265 (w668174.w093978 E hoff)
  have w172296 : ∀ v, (E.z v).v463997 = z.v463997 := fun v => by
    rw [w081051, w058570.v050755, w058570.w882102]
  have w115941 : |F.v463997| ≤ 2 * k := by
    rw [w517647, w668174.w818702 E hoff, Finset.sum_congr rfl (fun v _ => w172296 v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left w305968 (Nat.cast_nonneg _)
  have w775088 := IsRat.smul w.w727006 (IsRat.w219048 w.w727006 w549770 w736285) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← w560912.w500733] at w775088
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ w308160.le, one_div]
  rw [hc] at w775088
  have w794563 : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, w704217, w453784⟩ := w286148 P₁ hP₁
  have hp₁ := (hprime P₁ hP₁ w053083 w704217 w453784).2
  have w770440 := w403707 w.w727006 E w578897 (by omega : 1 ≤ R) w146387 w120792 hH w109029
  have w881833 : ∑ v, w.d.D (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left w201816 (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have w032394 := w270893 hS hL2 hLc w917660 w787851 (hf₀ P₁) ha w071735 w119461 w942730 w394241 hR1 w551013
  rw [div_le_iff₀ w794563] at w032394
  have hsz₁ := w455764 P₁ hP₁
  refine ⟨_, f₀, w775088.mono ?_ ?_, hf₀, ?_, v052466.w953472.mono ω w926297 w531659 fun P hP w676923 E₁ E₂ hE w441161 => ?_⟩
  · rw [w181890, div_mul_eq_mul_div, one_mul, div_le_iff₀ w794563]
    have h1 : (k : ℝ) * R + |F.v463997| ≤ k * (100 * l * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left w551013 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * L ^ 2 + 6) ≤ k * l * (100 * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left w239942 (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * L ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 w794563.le
    linarith
  · generalize hI1 : (∫ μ, (w734125 k f μ : ℝ)) = w774279 at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = w932084 at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ w794563]
    have hm := mul_le_mul_of_nonneg_left hp₁ w071735
    have hmid : Real.log Q * (2 * w774279 / l - w932084 / l) * (k * l) = Real.log Q * (k * (2 * w774279 - w932084)) := by
      field_simp
    have w354342 : (B + Real.log Q * (2 * w774279 / l - w932084 / l) + l * L ^ 40) * (k * l) =
        B * (k * l) + Real.log Q * (2 * w774279 / l - w932084 / l) * (k * l) + l * L ^ 40 * (k * l) := by ring
    rw [w354342, hmid]
    try rw [← w517647] at w770440
    try rw [← w517647] at hm
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have := (hprime P hP w676923 hE w441161).1
    linarith [(w455764 P hP).2.2.2.1]

end w883580
