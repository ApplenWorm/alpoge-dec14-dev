module
public import P.M85044
public import P.M83406
public import P.M01379
public import P.M49581
public import P.M68111

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341
open w357961 w903466 v767560

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

namespace w711737

theorem w930730 {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have w788689 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have w886000 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have w463900 : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [w886000]; exact Real.log_le_log (by positivity) hsq
  have w823810 : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) w463900 w823810 (by positivity)

theorem w716618 {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have w308160 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have w621878 : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg w621878 hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left w308160 hn2) w621878
  have w211546 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right w211546 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have w747348 : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have w583709 : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have w993088 : 0 ≤ n * l := mul_nonneg (by linarith) w308160
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end w711737

theorem w374966 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.w492462 →
      -h.w445346 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) ≤ -h.w445346 (E.w977455 e e) + w877549 h c E Hp := by
  obtain ⟨w809109, w916902, hreg⟩ := w233020.w067184 h
  have w579870 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have w628739 : 0 ≤ Real.log w809109 := Real.log_nonneg w916902
  refine ⟨2 * Real.log w809109 + 8 * Real.log (Fintype.card h.D) + 10, by positivity,
    fun {k} E p Hp _ hHp h1 h2 e he1 w441559 => ?_⟩
  have hw : h.W.v968609 (E.w977455 e e) := (E.tov999155.w686196 (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := w904492.w781849 p e
  have htF : (toF t : Matrix Unit (Fin e) L) = w904492.w781849 ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, w904492.w781849]
  have w615317 : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have w115161 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, w904492.w781849]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have w912555 := hreg t _ w115161
  have w128625 : 0 < w809109 * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have w573381 := h.toExt.w101234 (E.w977455 e e) hw t w128625 w912555
  rw [htF] at w573381
  have hk : h.W.v968609 (E.w977455 e e ⊓ (⊥ : h.W.M.Sub Unit).v663963 (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) :=
    v747052.v968609.inf hw (v747052.v968609.comap _ (v747052.v968609.bot _))
  have hK := h.toExt.w587097 _ hk
  have hτ : 0 ≤ h.A.v918804 (v675756 h.ω t) (h.e (Fin e) (E.w977455 e e)) / Fintype.card h.D :=
    div_nonneg (w773256.w827549 _ (h.w918207 _ hw)) (Nat.cast_nonneg _)
  have hlg : w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ w322504.w553964 (⊤ : h.W.M.Sub Unit) := w322504.w367611.monotone le_top
      _ = 1 := by rw [w322504.w038050, h.W.mass]; simp
  have w587115 : Real.log (w809109 * (Hp : ℝ) ^ (e - 1)) = Real.log w809109 + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have w248166 : 0 ≤ Real.log (w809109 * (Hp : ℝ) ^ (e - 1)) := by
    rw [w587115]; have := Real.log_nonneg w615317; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at w573381
  push_cast at w573381
  have w221876 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have w119855 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have w270717 : (e : ℝ) ≤ 2 * E.w492462 := by exact_mod_cast w441559
  have w112784 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, w045662⟩ := w711737.w930730 w270717 w112784 w221876 w119855
  have w575453 : w894435 (e + 1) ≤ 2 * ((E.w492462 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1))) := by
    unfold w894435; push_cast; exact w045662
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.w492462 : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have w320912 : 0 ≤ Real.log Hp := Real.log_nonneg w615317
  have w832961 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.w492462 : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem w320912
  have w107672 : w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) *
      Real.log (w809109 * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (w809109 * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg w248166
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.w492462 : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) w579870
  have w844735 : Real.log w809109 + 2 * ((E.w492462 : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.w492462 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)))) +
      4 * ((E.w492462 : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      w877549 h (2 * Real.log w809109 + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [w974301]
    unfold v095923
    exact w711737.w716618 (by linarith) hℓ (w293266 h E) w628739 w579870 w320912
  linarith [w587115]

end w883580.Field.w696189.w098341
