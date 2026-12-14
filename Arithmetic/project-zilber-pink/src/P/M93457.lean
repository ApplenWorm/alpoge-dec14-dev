module
public import P.M70160
public import P.M70818
public import P.M29175
public import P.M76730
public import P.M23598
public import P.M03037
public import P.M98091
public import P.M42796
public import P.M97998
public import P.M61408
public import P.M49382
public import P.M05922
public import P.M17843
public import P.M58307
public import P.M42902
public import P.M27182
public import P.M07097
public import P.M13752
public import P.M11882

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

set_option maxHeartbeats 800000 in
theorem w893449 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : w131897 → w778835 w.D q₀) (Y : w131897 → w778835 w.D q') (y : w.W.M.F)
    (f₀ : Nat.Primes → ℝ),
    w.w913560 ω S G → w.w809109 ≤ w046264 → 2 ≤ w046264 → w046264 ^ c ≤ S → Real.log S ≤ w046264 → (∀ P ∈ ω.S, Real.log P ≤ w046264) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ w046264 ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    w369767 (v908891 X Y) → w.IsRat y R₀ B → R₀ ≤ 100 * w046264 ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : w131897 → ZMod ((P : ℕ) ^ 1), w.w625872 P 1 (v918804 S) E (w.w623945 β X) →
      dist (w.v040221 P y) (w.v886128.w173384 P (fun μ => f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : w131897 → ZMod ((P : ℕ) ^ 1), w369767 (v908891 E E₀) ∧
      ∀ v : ℕ, v < k → w.w625872 P 1 (v918804 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.w623945 β (w.w425505 β X fun o => -(v : 𝓞 L) * w.w623945 β Y o))) →
    ∃ (u : w.W.M.F) (g : Nat.Primes → ℝ),
      w.IsRat u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (w734125 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * w046264 ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.w953472 (S ^ 9)⁻¹ fun P => ∀ E E₀ : w131897 → ZMod ((P : ℕ) ^ 1), w369767 (v908891 E E₀) →
        (∀ v : ℕ, v < k → w.w625872 P 1 (v918804 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (w.w623945 β (w.w425505 β X fun o => -(v : 𝓞 L) * w.w623945 β Y o))) →
        dist (w.v040221 P u) (w.v886128.w173384 P (fun μ => w734125 k f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E) ⊞₂
          w.v886128.w173384 P (fun μ => (f μ - w734125 k f μ) / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨42, ?_⟩
  intro w ω β S G w046264 l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg w916902 hL2 hLc w702144 w011886 w917660 w667311 hfm hfl hfμ w596599 hPl
    w809222 w394241 w146387 w119461 hB he hXY hy hR₀ hf₀ w565609 w530002 w286148
  have w202966 : w883580.w913560 ω S G := hreg.1
  have hω : w.w231743 ω := hreg.2.1
  have hS : 100 ≤ S := w202966.1
  have w903318 : S ^ 50 ≤ G := w202966.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := w202966.2.2.2
  have w384665 : w.w809109 ^ 10 ≤ S := hreg.2.2
  have w565129 : w046264 ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLc
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w713276 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.w654244
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := w713276
  have w239942 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) w917660
  have w308160 : 0 < l := by linarith
  have w787851 : Real.log l ≤ w046264 := by
    have h1 := hPl P₀ hP₀
    have h2 := w011886 P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log w308160 h3
    linarith
  have w578897 : 1 ≤ k := by omega
  have w942730 : (3 : ℝ) ≤ k := by exact_mod_cast w809222
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast w146387
  obtain ⟨z, N, w802131, hzint, hN, w305968, w201816, w775185⟩ := w746688 w hy w239942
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
  have w551013 : (R : ℝ) ≤ 100 * l * w046264 ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [w726349]
    nlinarith
  choose g w711106 w101366 using fun v : Fin k => w309963 (w.v072991 β) hXY ((v : ℕ) : 𝓞 L)
  have hfin : ∀ v, w.w152852 (g v • z) := fun v => by
    rw [w058570.v050755]; exact w.w931878 _ w802131
  have hint : ∀ v, w904492.w327685 (g v • z) R := fun v => by
    rw [w058570.v050755]; exact w357961.w075803.w352097.w028290 w484762 _
  obtain ⟨E, w081051, w109029, w120792, hH⟩ : ∃ E : w.w555175 k, (∀ v, E.z v = g v • z) ∧
      (∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) ∧ (∀ v, E.R v = R) ∧ E.H = k :=
    ⟨w738321.w159935 w w578897 (fun v => g v • z) R hfin hint, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have w181890 : (E.w492462 : ℝ) = k * R := by
    simp [w904492.v999155.w492462, w120792]
  have hDz : ∀ v, w.v319926 (E.z v) = w.v319926 z := fun v => by
    rw [w081051, w058570.v050755, w.w828727 _ w802131]
  set B' : ℝ := max B 0 with w162204
  have w031107 : 0 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  have w662159 : B' ≤ l * S := max_le hB (by positivity)
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with w140021
  have w890963 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have w071735 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hnb : w.w113777 w.w809109 E (Q + k) ≤ w.w809109 / 1000 * M₀ :=
    w738321.w176657 w E w578897 w146387 w181890 hH hDz (w201816.trans (mul_le_mul_of_nonneg_left hBB' w308160.le))
      (mul_nonneg w308160.le w031107) (by linarith)
  have w926297 := w613624 w ω hω E Q hnb
  have w531659 : ((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.w492462 : ℝ) + 1) * (w.w809109 / 1000 * M₀)) / ω.Λ) ≤
      (S ^ 9)⁻¹ := by
    rw [w181890]
    exact w427735.w896078 hS w903318 hΛ w565129 hL2 (by linarith) w394241 hR1 w551013 w239942 w667311 w662159 hQR w119461
      (by linarith) hdc w384665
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
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * w046264 ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => w058440 hS hL2 w565129 w917660 (hPl P hP) (w011886 P hP) w942730 w394241
  obtain ⟨w549770, w548380, w192890⟩ := w738321.w115757 w E w109029 w146387
  have w736285 : w032032 (E.v892529 ((Q : L), 1)) E.w492462 := w883580.w165265 w548380
  have w172296 : ∀ v, (E.z v).v463997 = z.v463997 := fun v => by
    rw [w081051, w058570.v050755, w058570.w882102]
  have w115941 : |(E.v892529 ((Q : L), 1)).v463997| ≤ 2 * k := by
    rw [w192890, Finset.sum_congr rfl (fun v _ => w172296 v),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left w305968 (Nat.cast_nonneg _)
  have w775088 := Ext.IsRat.smul (Ext.IsRat.w219048 w549770 w736285) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← w560912.w500733] at w775088
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ w308160.le, one_div]
  rw [hc] at w775088
  have w794563 : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, w704217, w453784⟩ := w286148 P₁ hP₁
  have w514865 : P₁ ∈ w.w467740 := hω hP₁
  have hsz₁ := w455764 P₁ hP₁
  have w220496 : ∀ v : Fin k, w205776 (g v) X = w.w425505 β X fun o => -((v : ℕ) : 𝓞 L) * w.w623945 β Y o := w711106
  have w570662 : ∀ E' : w904492.v999155 (w.A.res P₁).M k, E.w540751 (w.w526876 P₁ w514865) E' →
      dist (w.v040221 P₁ ((E.h w.W.mass).v892529 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).v892529 (((Q : ℤ) : w637941 P₁), ((1 : ℤ) : w637941 P₁))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.v040221 P₁ ((E.h w.W.mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : w637941 P₁), ((1 : ℤ) : w637941 P₁))) ≤ 1 :=
    by
      intro E' w745764
      obtain ⟨h1, h2⟩ := w053083 w514865 E' w745764
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
  have hy₁ : ∀ E : w131897 → ZMod ((P₁ : ℕ) ^ 1), w.w625872 P₁ 1 (v918804 S) E (w.w623945 β X) →
      dist (w.v040221 P₁ y) (w.v886128.w173384 P₁ (fun μ => f μ / l.toNNReal) (w117678 (P₁ : ℕ) 0 ∘ E)) ≤ f₀ P₁ := w530002 P₁ hP₁
  have w198886 : k ≤ (P₁ : ℕ) := by exact_mod_cast hsz₁.1
  have hp₁ := (w473238 w w514865 w809222 w198886 hfm w239942 hfl hfμ w596599 hsz₁.2.1 hsz₁.2.2.1 hX hY
    (hf₀ P₁) hy₁ w775185 g w220496 E w081051 w109029 w120792 w146387 w570662 w704217 w453784).2
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hp₁
  have w770440 := w.w949725.w254038 E w578897 (by omega : 1 ≤ R) w146387 w120792 hH w109029
  have w881833 : ∑ v, w.v319926 (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left w201816 (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have w032394 := w427735.w312034 hS hL2 hLc w917660 w787851 (hf₀ P₁) ha w071735 w119461 w942730 w394241 hR1 w551013 w110546 hdc w916902
  rw [div_le_iff₀ w794563] at w032394
  refine ⟨_, f₀, w775088.mono ?_ ?_, hf₀, ?_, v052466.w953472.mono ω w926297 w531659 fun P hP w676923 E₁ E₂ hE w441161 => ?_⟩
  · rw [w181890, div_mul_eq_mul_div, one_mul, div_le_iff₀ w794563]
    have h1 : (k : ℝ) * R + |(E.v892529 ((Q : L), 1)).v463997| ≤ k * (100 * l * w046264 ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left w551013 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * w046264 ^ 2 + 6) ≤ k * l * (100 * w046264 ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left w239942 (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * w046264 ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 w794563.le
    linarith
  · generalize hI1 : (∫ μ, (w734125 k f μ : ℝ)) = w774279 at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = w932084 at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ w794563]
    have hm := mul_le_mul_of_nonneg_left hp₁ w071735
    have hmid : Real.log Q * (2 * w774279 / l - w932084 / l) * (k * l) = Real.log Q * (k * (2 * w774279 - w932084)) := by
      field_simp
    have w354342 : (B + Real.log Q * (2 * w774279 / l - w932084 / l) + l * w046264 ^ 42) * (k * l) =
        B * (k * l) + Real.log Q * (2 * w774279 / l - w932084 / l) * (k * l) + l * w046264 ^ 42 * (k * l) := by ring
    rw [w354342, hmid]
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have w572634 : P ∈ w.w467740 := hω hP
    have w240261 := w455764 P hP
    have w553551 : ∀ E' : w904492.v999155 (w.A.res P).M k, E.w540751 (w.w526876 P w572634) E' →
        dist (w.v040221 P ((E.h w.W.mass).v892529 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).v892529 (((Q : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.v040221 P ((E.h w.W.mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 := by
      intro E' w745764
      obtain ⟨h1, h2⟩ := w676923 w572634 E' w745764
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
    have w883883 : ∀ E : w131897 → ZMod ((P : ℕ) ^ 1), w.w625872 P 1 (v918804 S) E (w.w623945 β X) →
        dist (w.v040221 P y) (w.v886128.w173384 P (fun μ => f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E)) ≤ f₀ P := w530002 P hP
    have w967363 : k ≤ (P : ℕ) := by exact_mod_cast w240261.1
    have := (w473238 w w572634 w809222 w967363 hfm w239942 hfl hfμ w596599 w240261.2.1 w240261.2.2.1 hX hY
      (hf₀ P) w883883 w775185 g w220496 E w081051 w109029 w120792 w146387 w553551 hE w441161).1
    simp only [Int.cast_natCast, Int.cast_one] at this
    linarith [w240261.2.2.2.1]

end w883580.Field.v690086
