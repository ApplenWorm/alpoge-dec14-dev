import P.M17409
import P.M38393
import P.M53745
import P.M22479

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w439130 w439130.D w357961.w560388.w846893
open w357961.w080701 (w702044)

def w528330 (cm w729349 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + w729349 a N d * (cm a N d + 1)

private theorem w420542 {F : Type} [Field F] [NumberField F]
    (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) :
    1 + Real.log |(discr F : ℝ)| ≤ w255201 G α β lam := by
  unfold w255201
  linarith [w203215 G, w552000 α, w552000 β, w893037 lam]

theorem w297383 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ w255201 G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ w255201 G α β lam ∧
      (w351061.ht t ≤ (w528330 (w998672 w579948) w322994) a N d *
        w255201 G α β lam ∨
       ∃ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F)
         (z : Fin 5 → 𝓞 F),
        w603371 a N w452882 ∧
        v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ (w528330
          (w998672 w579948) w322994) a N d * w255201 G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (w528330 (w998672
          w579948) w322994) a N d * w255201 G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (w528330 (w998672
          w579948) w322994) a N d * w255201 G α β lam ∧
        (∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤ (w528330 (w998672
          w579948) w322994) a N d * w255201 G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ (w528330 (w998672
          w579948) w322994) a N d * w255201 G α β lam ∧
        (∀ i, (w611698 w452882 m0 i).totalDegree ≤ w231904 a N d ∧
          (∀ m, Real.log (max 1 (house (((w611698 w452882 m0 i).coeff m : 𝓞 F) : F))) ≤
            (w528330 (w998672 w579948) w322994) a N d *
              w255201 G α β lam) ∧
          MvPolynomial.eval z (w611698 w452882 m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ w303618 a l * (w351061.ht t +
          (w528330 (w998672 w579948) w322994) a N d * w255201
            G α β lam)) ∧
        (d : ℝ) * (w351061.ht t - (w528330 (w998672 w579948)
          w322994) a N d * w255201 G α β lam) ≤ v023688 (Algebra.norm ℤ (z 0)) ∧
        v023688 (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (w351061.ht t + (w528330 (w998672
          w579948) w322994) a N d * w255201 G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (v163401 (w569867 w452882) (derivative
          (w569867 w452882))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := w420542 G α β lam
  have hL := w441119 F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have w672386 : (0 : ℝ) ≤ w998672 w579948 a N d := Nat.cast_nonneg _
  have w173639 : (0 : ℝ) ≤ w322994 a N d := Nat.cast_nonneg _
  have hc : (w528330 (w998672 w579948) w322994 a N d : ℝ) =
      w998672 w579948 a N d +
        w322994 a N d * (w998672 w579948 a N d + 1) := by
    push_cast [w528330]
    ring
  rw [hc]
  rcases w706114 a N d F hd G α β lam hD s t hst with w740289 |
    ⟨w452882, α₁, β₁, w359168, s', t', w736285, w166841, w344235, w811571, w690522, w005232, w254759, h1t, w432456, hlo, w974735, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ w998672 w579948 a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg w173639 h1) (by linarith : (0 : ℝ) ≤ w255201 G α β lam)]
  right
  obtain ⟨m0, z, w712491, hm0, hz, w888618, w821551, w299320, w333658, hxz⟩ :=
    w643708 a N d F hd w452882 s' t' _ (mul_nonneg w672386 (by linarith)) hD.a1 hD.N2
      w736285 w344235 w254759 h1t w432456 hw
  generalize w255201 G α β lam = X at *
  generalize (w998672 w579948 a N d : ℝ) = cm at *
  generalize (w322994 a N d : ℝ) = w729349 at *
  have w966046 : 0 ≤ X := by linarith
  have w895501 : cm * X ≤ (cm + w729349 * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg w173639 (by linarith : 0 ≤ cm + 1)) w966046]
  have w469301 : w729349 * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤ (cm + w729349 * (cm + 1)) * X := by
    nlinarith [mul_nonneg w173639 (sub_nonneg.2 hX), mul_nonneg w672386 w966046]
  have hqm : w729349 * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤ (cm + w729349 * (cm + 1)) * X := by
    nlinarith [mul_nonneg w173639 (sub_nonneg.2 hX)]
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨w452882, α₁, β₁, w359168, m0, z, w736285, w166841, fun i m => (w344235 i m).trans w895501, w811571.trans w895501,
    w690522.trans w895501, fun m => (w005232 m).trans w895501, hm0.trans w469301,
    fun i => ⟨(w712491 i).1, fun m => ((w712491 i).2.1 m).trans w469301, (w712491 i).2.2⟩, fun l => ?_, ?_, ?_,
    w299320, w333658, w254759, hxz⟩
  · have hwt : 0 ≤ w303618 a l := by fin_cases l <;> simp [w303618]
    exact (hz l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) w579870).trans w888618
  · exact w821551.trans (mul_le_mul_of_nonneg_left (by linarith) w579870)

def w316249 (c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (w915672 a N d + w383179 a N d + 1) * (4 * w687239 a N + 4)

theorem w807799 (c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    Q ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    (w915672 a N d + w383179 a N d) * (c1 a N d + 1) ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    2 * (2 * w687239 a N + 1) * c1 a N d ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) := by
  unfold w316249
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (w915672 a N d + w383179 a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (w915672 a N d + w383179 a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * w687239 a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * w687239 a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

private theorem w218425 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * w231904 a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * w231904 a N d := by
  unfold w231904 w427858
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have w388882 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (w687239 a N + 100 * a ^ 2 * N ^         4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (w687239 a N + 100 * a ^ 2 *        N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (w687239 a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (w687239 a N + 100 * a ^ 2 * N ^ 4 +        5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem w280588 (c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (w915672 a N d : ℝ) * (1 + c1 a N d * X) + w383179 a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d :
        ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * w687239 a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / w231904 a N d ≤
        (w687239 a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ w231904 a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX w619423 hlo w974735 w065503
  obtain ⟨w456038, w475049, w303567, w824431, w353047, w629055⟩ := w807799 c1 w915672 w383179 a N d J₀ Q
  obtain ⟨s1, s2⟩ := w218425 ha hN hd
  have w966046 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) w966046) w619423
  have e1 := below _ w456038
  have e2 := below _ w475049
  have w694113 := below _ w303567
  have w033666 := below _ w824431
  have w574061 := below _ w353047
  have w727708 := below _ w629055
  push_cast at e1 e2 w694113 w033666 w574061 w727708
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * w231904 a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * w231904 a N d := by
    exact_mod_cast s2
  have w855929 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have w462578 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have w425014 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have w293067 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w532320 : (0 : ℝ) < w231904 a N d := by
    have : 0 < w231904 a N d := by
      unfold w231904 w427858; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (w231904 a N d : ℝ)
  set n : ℝ := (w687239 a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have w143865 : 0 ≤ n := Nat.cast_nonneg _
  have w021170 : 0 ≤ c * X := mul_nonneg hc0 w966046
  have w767044 : 0 < h := by linarith
  have w513829 : 0 < m * h := mul_pos (by linarith) w767044
  have w371883 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) w767044.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨w513829, ?_, by linarith, by linarith, div_nonneg (by linarith) w513829.le,
    div_mul_cancel₀ _ w513829.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ w513829]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ w513829]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right w855929 w767044.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right w462578 w767044.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left w727708.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have w362322 : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ w532320 w513829]
      linarith [mul_le_mul_of_nonneg_right key w532320.le, mul_le_mul_of_nonneg_right r1 w767044.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((w915672 a N d : ℝ) + w383179 a N d) * (1 + c * X) ≤
        ((w915672 a N d : ℝ) + w383179 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 w767044.le]

def w562881 (w729349 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  w316249 (w528330 (w998672 w579948) w729349)
    (w639034 (w713290 w579948) w450743) (w712640 w579948)

theorem w772490 : w060578 (w562881 w322994) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst w619423
  obtain ⟨w110546, hX1, hXD, w387345⟩ := w297383 a N d F hd G α β lam hD s t hst
  have hc1 := (w807799 (w528330 (w998672 w579948)
    w322994) (w639034 (w713290 w579948) w450743)
    (w712640 w579948) a N d J₀ Q).2.2.2.1
  have hcR : (w528330 (w998672 w579948) w322994 a N d : ℝ) *
      w255201 G α β lam < w351061.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans w619423
  rcases w387345 with w740289 | ⟨w452882, α₁, β₁, w359168, m0, z, w736285, w166841, w344235, w811571, w690522, w005232, w672386, w712491, hz,
    hlo, w974735, hm0, w333658, w254759, hxz⟩
  · linarith
  obtain ⟨E₃, w303042, w380326, w516736⟩ := w658254 a N d F hd w452882 α₁ β₁ w359168 _
    (by positivity) w736285 w166841 w254759 w344235 w811571 w690522 w005232
  set c1 := w528330 (w998672 w579948) w322994
  have hΛ : 0 ≤ (c1 a N d : ℝ) * w255201 G α β lam := by positivity
  have w353545 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      w351061.ht t + c1 a N d * w255201 G α β lam := by simpa [w303618] using hz 0
  have w382720 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      w351061.ht t + c1 a N d * w255201 G α β lam := by simpa [w303618] using hz 2
  obtain ⟨E, w076856, w205827, w065503, w655835⟩ := w791861 a N d F hd w452882 m0 z E₃ _ _ hΛ
    (by linarith) w303042 w736285 w344235 w672386 w353545 w382720 hm0 w333658 w254759 hxz fun q => (w712491 q).2.2
  obtain ⟨w281186, w632629, w216735, w894379, w551961, w845335, w258043, w035608, w246520, w592248, w328836⟩ :=
    w280588 c1 (w639034 (w713290 w579948) w450743)
      (w712640 w579948) a N d J₀ Q hD.a1 hD.N2 w110546 _ _ _ (v023688 E) hX1 w619423 hlo w974735
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * w351061.ht t = J at *
  generalize (w351061.ht t + c1 a N d * w255201 G α β lam) / J = τ at *
  refine ⟨J, w452882, m0, z, τ, E, w632629, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans w216735,
    w551961, fun l => ⟨?_, ?_⟩, fun i => ⟨(w712491 i).1, fun m => ?_, (w712491 i).2.2⟩, w246520, w592248, w076856, w328836,
    fun p _ σ w772245 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(w303618 a l)) * w845335)
  · fin_cases l <;> simp [w303618] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((w712491 i).2.1 m) (Nat.cast_nonneg Q)).trans w894379
  · obtain ⟨w404911, w791923, w252570, hx', hm', w881007⟩ := w655835 p σ w772245
    exact ⟨_, _, _, w404911, w516736 p σ (fun h => w772245 (h.trans w205827)) hkp, w791923, w252570, hx', hm', w881007⟩

end w403962.w897473
