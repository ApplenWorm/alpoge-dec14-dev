import P.M70155
import P.M38139
import P.M59894
import P.M15990
import P.M35734
import P.M12567
import P.M96673
import P.M97048
import P.M05402

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

section Bounded

variable {K : Type} [Field K]

theorem w628007 {X Y : ℝ} {x y : K} (hx : w091271 X x)
    (hy : w091271 Y y) : w091271 (X * Y) (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

theorem w804838 {X Y : ℝ} {x y : K} (hx : w091271 X x)
    (hy : w091271 Y y) : w091271 (X + Y) (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem w879298 {X Y : ℝ} {x y : K} (hx : w091271 X x)
    (hy : w091271 Y y) : w091271 (X + Y) (x - y) :=
  ⟨hx.1.sub hy.1, fun σ => by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem w627372 {X : ℝ} {x : K} (hx : w091271 X x) (n : ℕ) :
    w091271 (X ^ n) (x ^ n) :=
  ⟨hx.1.pow n, fun σ => by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) n⟩

variable [NumberField K]

theorem w009942 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hX : 1 ≤ X) (hx : w091271 X x) (hx0 : x ≠ 0)
    (hy : w091271 Y y) (hy0 : y ≠ 0) : (X ^ d * Y)⁻¹ ≤ ‖σ x / σ y‖ := by
  have w180603 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := w180603.trans_le (hy.2 σ)
  have w660390 : (X ^ d)⁻¹ ≤ ‖σ x‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hX hd)).trans
      (w479892 σ hX hx hx0)
  have w315501 : Y⁻¹ * ‖σ y‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]
    exact hy.2 σ
  rw [norm_div, le_div_iff₀ w180603, mul_inv, mul_assoc]
  calc (X ^ d)⁻¹ * (Y⁻¹ * ‖σ y‖) ≤ (X ^ d)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left w315501 (inv_nonneg.mpr (pow_nonneg (by linarith) d))
    _ = (X ^ d)⁻¹ := mul_one _
    _ ≤ ‖σ x‖ := w660390

theorem w599800 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hY : 1 ≤ Y) (hx : w091271 X x) (hy : w091271 Y y)
    (hy0 : y ≠ 0) : ‖σ x / σ y‖ ≤ X * Y ^ d := by
  have w180603 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have w948063 : 0 < Y ^ d := pow_pos (by linarith) d
  have w966046 : 0 ≤ X := (norm_nonneg _).trans (hx.2 σ)
  have hy' : (Y ^ d)⁻¹ ≤ ‖σ y‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hY hd)).trans
      (w479892 σ hY hy hy0)
  rw [norm_div, div_le_iff₀ w180603]
  calc ‖σ x‖ ≤ X := hx.2 σ
    _ = X * Y ^ d * (Y ^ d)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ w948063.ne', mul_one]
    _ ≤ X * Y ^ d * ‖σ y‖ := mul_le_mul_of_nonneg_left hy' (mul_nonneg w966046 w948063.le)

theorem w163466 {X Y T : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (w029736 : X ≤ T) (w492727 : Y ≤ T)
    (d : ℕ) : X ^ d * Y ≤ T ^ (d + 1) := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hX w029736 d) w492727 hY (pow_nonneg (hX.trans w029736) d)

theorem w910663 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    {X Y T : ℝ} {x y : K} (hX : 1 ≤ X) (w029736 : X ≤ T) (w492727 : Y ≤ T)
    (hx : w091271 X x) (hx0 : x ≠ 0) (hy : w091271 Y y) (hy0 : y ≠ 0) :
    (T ^ (d + 1))⁻¹ ≤ ‖σ x / σ y‖ := by
  have w180603 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := w180603.trans_le (hy.2 σ)
  exact (inv_anti₀ (mul_pos (pow_pos (by linarith) d) hY)
    (w163466 (by linarith) hY.le w029736 w492727 d)).trans
      (w009942 σ hd hX hx hx0 hy hy0)

end Bounded

theorem w411658 {X : ℝ} (hX : 0 < X) (n : ℕ) : 1 / (X + 1) ^ n ≤ (X ^ n)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (pow_pos hX n) (pow_le_pow_left₀ hX.le (by linarith) n)

theorem w752710 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : w733343 k H a u) {r : ℕ} (hr : r < w558593 k) {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (w365541 : w467722 u (w558593 k) r β Q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (D : K),
      Module.finrank ℚ K ≤ k.factorial ∧ D ≠ 0 ∧
      w091271 ((w064057 k H : ℝ) + 1) D ∧
      ∀ i, ∃ t : K, σ t = β i ∧ w091271 ((w064057 k H : ℝ) + 1) t ∧
        ∀ n, ∃ y : K, w091271 ((w064057 k H : ℝ) + 1) y ∧
          (Q i).coeff n = σ y / σ D := by
  obtain ⟨K, w768789, iN, σ, -, w795580, -, w394419⟩ :=
    w611918 k H a u hrec
  obtain ⟨s', β', Q', D, hD0, w826361, w480332, hQb, w249287⟩ := w394419 r hr
  have hle : ((w064057 k H : ℕ) : ℝ) ≤ (w064057 k H : ℝ) + 1 := by
    linarith
  refine ⟨K, w768789, iN, σ, D, w795580, hD0, w429972 hle w826361, fun i => ?_⟩
  obtain ⟨i', hβ', hQ'⟩ := w002088 w616125 w365541 w249287 i
  have w308162 : σ (β' i') = β i := hβ'
  have w293485 : C (σ D)⁻¹ * (Q' i').map σ = Q i := hQ'
  refine ⟨β' i', w308162, w429972 hle (w480332 i'), fun n =>
    ⟨(Q' i').coeff n, w429972 hle (hQb i' n), ?_⟩⟩
  rw [← w293485, coeff_C_mul, coeff_map, inv_mul_eq_div]

theorem w967092 :
    w560042 (fun k H => (w064057 k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (w064057 k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (w064057 k H + 1) ^ (k.factorial + 1))
      (fun k H => (5 * (w064057 k H + 1)) ^ (2 * (k.factorial + 1)))
      (fun k H => (3 * (w064057 k H + 1)) ^ (k.factorial + 1)) := by
  intro k H a' u hrec r hr s β Q w365541 hD w854758 hst w760782
  have hcan := w349174 w616125 w305472
  obtain ⟨-, hq, w005232⟩ := hcan k H a' u hrec r hr s β Q w365541
  have hs : 0 < s := (w143782 w365541.2.1 hD).1
  obtain ⟨i₀, hi₀, w059454⟩ := w053134 k H a' u hrec r hr s β Q w365541 hs w760782
  obtain ⟨he, j, hj, w095346, w950678⟩ :=
    w407836 hcan k H a' u hrec r hr s β Q w365541 hs hst w760782
  obtain ⟨j', -, w894749, w688553, hb1, hA, w239942, hlr, w800729⟩ :=
    w853229 w365541.1 hq w005232 hi₀ w059454 hj w095346 w950678 he hD w854758 hst w760782
  obtain ⟨K, w768789, iN, σ, D, w795580, hD0, w826361, w270241⟩ := w752710 hrec hr w365541
  set M : ℝ := (w064057 k H : ℝ) + 1 with w357003
  have hM : 1 ≤ M := by
    rw [w357003]
    linarith [(Nat.cast_nonneg (w064057 k H) : (0 : ℝ) ≤ _)]
  have w646646 : 0 < M := by linarith
  obtain ⟨p, hp, hpb, hcp⟩ := w270241 i₀
  obtain ⟨t, ht, w802162, hct⟩ := w270241 j
  obtain ⟨-, -, -, w351557⟩ := w270241 j'
  obtain ⟨a1, w330441, w350689⟩ := hcp 1
  obtain ⟨a0, w335646, ha0⟩ := hcp 0
  obtain ⟨x1, w290878, hx1⟩ := hct 1
  obtain ⟨x0, w006031, hx0⟩ := hct 0
  obtain ⟨w223984, w034321, hy1⟩ := w351557 1
  obtain ⟨w253539, w970697, hy0⟩ := w351557 0
  have w404064 : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hp0 : p ≠ 0 := fun h => w365541.2.1 i₀ (by rw [← hp, h, map_zero])
  have w205544 : σ p ≠ 0 := (map_ne_zero σ).mpr hp0
  have w429281 : starRingEnd ℂ ((Q j).coeff 1) = σ w223984 / σ D := by rw [← hy1, w894749, coeff_map]
  have w068890 : starRingEnd ℂ ((Q j).coeff 0) = σ w253539 / σ D := by rw [← hy0, w894749, coeff_map]
  have w588651 : ∀ n, ((Q i₀).coeff n).im = 0 := fun n => by
    have h := congrArg (fun P => P.coeff n) w688553
    simp only [coeff_map] at h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_im] at h2
    linarith
  set A := ((Q i₀).coeff 1).re with w948971
  set z : ℂ := -2 * starRingEnd ℂ ((Q j).coeff 1) / (A : ℂ) with w080598
  set c : ℂ := (Q j).coeff 0 * z with w839225
  obtain ⟨w922698, w921895, w997474, w353262⟩ := w800729 A z c rfl rfl rfl
  have w539986 : (A : ℂ) = σ a1 / σ D := by
    rw [← w350689]
    exact Complex.ext (by simp [w948971]) (by simp [w588651 1])
  have w721684 : a1 ≠ 0 := fun h => by
    rw [h, map_zero, zero_div] at w539986
    exact w921895.ne' (Complex.ofReal_eq_zero.mp w539986)
  have w613231 : σ a1 ≠ 0 := (map_ne_zero σ).mpr w721684
  have w709511 : x1 ≠ 0 := fun h => hb1 (by rw [hx1, h, map_zero, zero_div])
  have w761728 : ‖(Q j).coeff 1‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx1, pow_succ']
    exact w599800 σ w795580 hM w290878 w826361 hD0
  have w795263 : ‖(Q j).coeff 0‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx0, pow_succ']
    exact w599800 σ w795580 hM w006031 w826361 hD0
  have w621878 : ‖c‖ = ‖(Q j).coeff 0‖ := by rw [w839225, norm_mul, w922698, mul_one]
  have hMp : 0 < M ^ (k.factorial + 1) := pow_pos w646646 _
  refine ⟨β j / (w966123 β : ℂ), z, A, -2 * c.im, -2 * c.re,
    ((Q i₀).coeff 0).re + 2 * c.re, w239942, w922698, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w353262⟩
  ·
    push_cast
    rw [← w357003]
    have w800715 : (M ^ (k.factorial + 1))⁻¹ ≤ ‖(Q j).coeff 1‖ := by
      rw [hx1]
      exact w910663 σ w795580 hM le_rfl le_rfl w290878 w709511 w826361 hD0
    calc 1 / (M ^ (k.factorial + 1) + 1) ≤ (M ^ (k.factorial + 1))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hMp (by linarith)
      _ ≤ ‖(Q j).coeff 1‖ := w800715
      _ ≤ A := by rw [hA]; linarith [norm_nonneg ((Q j).coeff 1)]
  · push_cast
    rw [← w357003, hA]
    linarith
  · push_cast
    rw [← w357003]
    calc |-2 * c.im| = 2 * |c.im| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [w621878]; linarith
  · push_cast
    rw [← w357003]
    calc |-2 * c.re| = 2 * |c.re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [w621878]; linarith
  ·
    intro q hq
    push_cast
    rw [← w357003]
    have hlq : (β j / (w966123 β : ℂ)) ^ q - 1 = σ (t ^ q - p ^ q) / σ (p ^ q) := by
      rw [← hi₀, ← hp, ← ht, map_sub, map_pow, map_pow, div_pow,
        div_sub_one (pow_ne_zero _ w205544)]
    have htp : t ^ q - p ^ q ≠ 0 := fun h => hlr q hq (by
      rw [← sub_eq_zero, hlq, h, map_zero, zero_div])
    have hMq : 1 ≤ M ^ q := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ q := le_self_pow₀ (by norm_num) hq.ne'
    have w029736 : M ^ q + M ^ q ≤ (3 * M) ^ q := by
      rw [mul_pow]
      nlinarith
    have w492727 : M ^ q ≤ (3 * M) ^ q := pow_le_pow_left₀ w646646.le (by linarith) q
    have hb := w910663 σ w795580 (by linarith) w029736 w492727
      (w879298 (w627372 w802162 q) (w627372 hpb q))
      htp (w627372 hpb q) (pow_ne_zero q hp0)
    have e : ((3 * M) ^ q) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm q]
    rw [← hlq, e] at hb
    exact (w411658 (pow_pos (by linarith) _) q).trans hb
  ·
    intro m w713276
    push_cast
    rw [← w357003]
    have hlm : (β j / (w966123 β : ℂ)) ^ m - z =
        σ (t ^ m * a1 + (w223984 + w223984) * p ^ m) / σ (p ^ m * a1) := by
      rw [w080598, w429281, w539986, ← hi₀, ← hp, ← ht]
      simp only [map_add, map_mul, map_pow, div_pow]
      field_simp
      ring
    have hnum : t ^ m * a1 + (w223984 + w223984) * p ^ m ≠ 0 := fun h => w713276 (by
      rw [← sub_eq_zero, hlm, h, map_zero, zero_div])
    have w426712 : 1 ≤ M ^ m := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have w029736 : M ^ m * M + (M + M) * M ^ m ≤ (3 * M) ^ (m + 1) := by
      rw [mul_pow, pow_succ M m]
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos w646646 m) w646646).le]
    have w492727 : M ^ m * M ≤ (3 * M) ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ w646646.le (by linarith) _
    have hb := w910663 σ w795580 (by nlinarith) w029736 w492727
      (w804838
        (w628007 (w627372 w802162 m) w330441)
        (w628007 (w804838 w034321 w034321)
          (w627372 hpb m)))
      hnum (w628007 (w627372 hpb m) w330441)
      (mul_ne_zero (pow_ne_zero m hp0) w721684)
    have e : ((3 * M) ^ (m + 1)) ^ (k.factorial + 1) =
        ((3 * M) ^ (k.factorial + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
    rw [← hlm, e] at hb
    exact (w411658 (pow_pos (by linarith) _) (m + 1)).trans hb
  ·
    rcases w997474 with hneg | w579418
    · left
      push_cast
      rw [← w357003]
      have w186312 : ((((Q i₀).coeff 0).re : ℝ) : ℂ) = (Q i₀).coeff 0 :=
        Complex.ext (by simp) (by simp [w588651 0])
      have w772666 : starRingEnd ℂ z = -2 * (Q j).coeff 1 / A := by
        rw [w080598]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
      have hg0 : ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ) =
          σ (a0 * a1 - ((x0 * w223984 + x0 * w223984) + (w253539 * x1 + w253539 * x1))) / σ (D * a1) := by
        calc ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ)
            = (Q i₀).coeff 0 + (c + starRingEnd ℂ c) := by
              rw [Complex.add_conj]
              push_cast
              rw [w186312]
          _ = (Q i₀).coeff 0 + ((Q j).coeff 0 * z +
                starRingEnd ℂ ((Q j).coeff 0) * starRingEnd ℂ z) := by
              rw [w839225, map_mul]
          _ = σ (a0 * a1 - ((x0 * w223984 + x0 * w223984) + (w253539 * x1 + w253539 * x1))) / σ (D * a1) := by
              rw [w772666, w080598, w429281, w068890, ha0, hx0, hx1, w539986]
              simp only [map_sub, map_add, map_mul]
              field_simp
              ring
      have w143865 : a0 * a1 - ((x0 * w223984 + x0 * w223984) + (w253539 * x1 + w253539 * x1)) ≠ 0 := fun h => by
        rw [h, σ.map_zero, zero_div] at hg0
        exact hneg.ne (Complex.ofReal_eq_zero.mp hg0)
      have w029736 : M * M + ((M * M + M * M) + (M * M + M * M)) ≤ (5 * M) ^ 2 := by nlinarith
      have w492727 : M * M ≤ (5 * M) ^ 2 := by nlinarith
      have hb := w910663 σ w795580 (by nlinarith) w029736 w492727
        (w879298 (w628007 w335646 w330441)
          (w804838
            (w804838 (w628007 w006031 w034321)
              (w628007 w006031 w034321))
            (w804838 (w628007 w970697 w290878)
              (w628007 w970697 w290878))))
        w143865 (w628007 w826361 w330441) (mul_ne_zero hD0 w721684)
      rw [← hg0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← pow_mul] at hb
      calc 1 / ((5 * M) ^ (2 * (k.factorial + 1)) + 1)
          ≤ ((5 * M) ^ (2 * (k.factorial + 1)))⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (pow_pos (by linarith) _) (by linarith)
        _ ≤ -(((Q i₀).coeff 0).re + 2 * c.re) := hb
    · exact Or.inr w579418

theorem w634150 : w546337 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => w252459.to_comp.comp hf hg
  have hM : Computable fun p : ℕ × ℕ => w064057 p.1 p.2 + 1 :=
    add w397850 (.const 1)
  have hF : Computable fun p : ℕ × ℕ => p.1.factorial + 1 :=
    add (w440541.to_comp.comp Computable.fst) (.const 1)
  have ha : Computable fun p : ℕ × ℕ =>
      (w064057 p.1 p.2 + 1) ^ (p.1.factorial + 1) := pow hM hF
  have hb : Computable fun p : ℕ × ℕ =>
      2 * (w064057 p.1 p.2 + 1) ^ (p.1.factorial + 1) := mul (.const 2) ha
  have hg : Computable fun p : ℕ × ℕ =>
      (5 * (w064057 p.1 p.2 + 1)) ^ (2 * (p.1.factorial + 1)) :=
    pow (mul (.const 5) hM) (mul (.const 2) hF)
  have hκ : Computable fun p : ℕ × ℕ =>
      (3 * (w064057 p.1 p.2 + 1)) ^ (p.1.factorial + 1) :=
    pow (mul (.const 3) hM) hF
  exact ⟨fun k H => (w064057 k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (w064057 k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (w064057 k H + 1) ^ (k.factorial + 1),
    fun k H => (5 * (w064057 k H + 1)) ^ (2 * (k.factorial + 1)),
    fun k H => (3 * (w064057 k H + 1)) ^ (k.factorial + 1), ha, hb, hb, hg, hκ,
    w967092⟩

end w439130.v447140.v204334
