module
public import P.M10717

public section

namespace w387988.w875162

open w351061 Real Complex UpperHalfPlane

private lemma w061782 {a b : ℂ} (h : (b / a).im ≠ 0) : LinearIndependent ℝ ![a, b] := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  rw [Complex.real_smul, Complex.real_smul] at hst
  have h1 : (s : ℂ) + t * (b / a) = 0 := by
    field_simp
    linear_combination hst
  have h2 := congrArg Complex.im h1
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add, zero_im] at h2
  have ht : t = 0 := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 h
  subst ht
  simpa using h1

private noncomputable def w951001 (a b : ℂ) (h : (b / a).im ≠ 0) : PeriodPair := ⟨a, b, w061782 h⟩

private lemma w681977 {L Λ : PeriodPair} (p q r s e : ℤ) (he : e * e = 1) (hd : p * s - q * r = e)
    (h₁ : Λ.ω₁ = p * L.ω₁ + q * L.ω₂) (h₂ : Λ.ω₂ = r * L.ω₁ + s * L.ω₂) : Λ.lattice = L.lattice := by
  ext x
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * p + n * r, m * q + n * s, ?_⟩
    rw [h₁, h₂]; push_cast; ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨e * (m * s - n * r), e * (n * p - m * q), ?_⟩
    rw [h₁, h₂]
    have w579870 : (p * s - q * r) * e = 1 := by rw [hd, he]
    have hd' : ((p : ℂ) * s - q * r) * e = 1 := by exact_mod_cast w579870
    push_cast
    linear_combination (m * L.ω₁ + n * L.ω₂) * hd'

private lemma w126659 {L Λ : PeriodPair} (h : Λ.lattice = L.lattice) :
    Λ.weierstrassP = L.weierstrassP := by
  unfold PeriodPair.weierstrassP; rw [h]

private lemma w796638 {L Λ : PeriodPair} (h : Λ.lattice = L.lattice) : Λ.G = L.G := by
  unfold PeriodPair.G; rw [h]

private lemma v136727 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  have h0 : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  intro w588651
  have w795422 : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [w588651])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, Complex.real_smul, w795422]; field_simp; push_cast; ring)
  norm_num at this

private lemma w453894 (L : PeriodPair) : ∃ Λ : PeriodPair, Λ.lattice = L.lattice ∧ w707386 Λ := by
  have h0 : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hi := v136727 L
  set ε : ℤ := if 0 < (L.ω₂ / L.ω₁).im then 1 else -1 with hε
  have hε2 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hpos : 0 < ((ε * L.ω₂) / L.ω₁).im := by
    rw [mul_div_assoc]
    rw [hε]; split_ifs with hc
    · simpa using hc
    · push_cast; simp only [neg_mul, one_mul, neg_im]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hc) hi)
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd (UpperHalfPlane.mk _ hpos)
  have hw := UpperHalfPlane.coe_specialLinearGroup_apply g (UpperHalfPlane.mk _ hpos)
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at hw
  set w : ℂ := ((g • UpperHalfPlane.mk _ hpos : ℍ) : ℂ) with w381514
  set τ := (ε * L.ω₂) / L.ω₁ with hτ
  have w557112 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.prop; rw [Matrix.det_fin_two] at this; exact this
  have key : (g 0 0 * ε * L.ω₂ + g 0 1 * L.ω₁) / (g 1 0 * ε * L.ω₂ + g 1 1 * L.ω₁) = w := by
    rw [hw]
    have e1 : (g 0 0 : ℂ) * ε * L.ω₂ + g 0 1 * L.ω₁ = (g 0 0 * τ + g 0 1) * L.ω₁ := by
      rw [hτ]; field_simp
    have e2 : (g 1 0 : ℂ) * ε * L.ω₂ + g 1 1 * L.ω₁ = (g 1 0 * τ + g 1 1) * L.ω₁ := by
      rw [hτ]; field_simp
    rw [e1, e2, mul_div_mul_right _ _ h0]
  have w648883 : w.im ≠ 0 := (UpperHalfPlane.im_pos _).ne'
  refine ⟨w951001 (g 1 0 * ε * L.ω₂ + g 1 1 * L.ω₁) (g 0 0 * ε * L.ω₂ + g 0 1 * L.ω₁) (key ▸ w648883), ?_, ?_⟩
  · refine w681977 (g 1 1) (g 1 0 * ε) (g 0 1) (g 0 0 * ε) ε hε2 ?_ ?_ ?_
    · linear_combination ε * w557112
    · simp [w951001]; ring
    · simp [w951001]; ring
  · obtain ⟨hn, hr⟩ := hg
    have hn' : 1 ≤ normSq w := hn
    have hr' : |w.re| ≤ 1 / 2 := hr
    unfold w707386 w951001
    dsimp only
    rw [key]
    refine ⟨?_, hr'⟩
    have hw1 : 1 ≤ ‖w‖ := by
      rw [Complex.normSq_eq_norm_sq] at hn'
      nlinarith [norm_nonneg w]
    set A := (g 1 0 : ℂ) * ε * L.ω₂ + g 1 1 * L.ω₁
    set B := (g 0 0 : ℂ) * ε * L.ω₂ + g 0 1 * L.ω₁
    rcases eq_or_ne A 0 with hA | hA
    · rw [hA, norm_zero]; exact norm_nonneg _
    · have : B = w * A := by rw [← key]; field_simp
      rw [this, norm_mul]
      nlinarith [norm_nonneg A]

private lemma w928661 (Λ : PeriodPair) (h : ℂ) (h2 : 2 * h ∈ Λ.lattice) (hn : h ∉ Λ.lattice) :
    4 * Λ.weierstrassP h ^ 3 - Λ.g₂ * Λ.weierstrassP h - Λ.g₃ = 0 := by
  have hd : Λ.derivWeierstrassP h = 0 := by
    have e1 := Λ.derivWeierstrassP_add_coe (-h) ⟨2 * h, h2⟩
    have e2 := Λ.derivWeierstrassP_neg h
    rw [show -h + 2 * h = h by ring, e2] at e1
    linear_combination e1 / 2
  have := Λ.derivWeierstrassP_sq h hn
  rw [hd] at this
  linear_combination -this

private lemma w246770 {g₂ g₃ a b c : ℂ} (ha : 4 * a ^ 3 - g₂ * a - g₃ = 0)
    (hb : 4 * b ^ 3 - g₂ * b - g₃ = 0) (hc : 4 * c ^ 3 - g₂ * c - g₃ = 0) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (6 * a ^ 2 - g₂ / 2) * (6 * b ^ 2 - g₂ / 2) * (6 * c ^ 2 - g₂ / 2) = -(g₂ ^ 3 - 27 * g₃ ^ 2) / 2 := by
  have h1 : 4 * (a ^ 2 + a * b + b ^ 2) = g₂ := by
    have : (a - b) * (4 * (a ^ 2 + a * b + b ^ 2) - g₂) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hab
    · linear_combination h
  have h2 : 4 * (a ^ 2 + a * c + c ^ 2) = g₂ := by
    have : (a - c) * (4 * (a ^ 2 + a * c + c ^ 2) - g₂) = 0 := by linear_combination ha - hc
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hac
    · linear_combination h
  have hs : c = -a - b := by
    have : (b - c) * (a + b + c) = 0 := by linear_combination (h1 - h2) / 4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hbc
    · linear_combination h
  have hg3 : g₃ = 4 * a ^ 3 - g₂ * a := by linear_combination -ha
  subst hs
  rw [hg3, ← h1]
  ring

private lemma w163658 {W : WeierstrassCurve ℂ} {P : W.toAffine.Point} (h : P ≠ 0) :
    P.xRep = ![P.xRep 0, 1] := by
  cases P with
  | zero => exact absurd rfl h
  | some x y hxy => simp [WeierstrassCurve.Affine.Point.xRep]

private lemma v288850 {W : WeierstrassCurve ℂ} {Λ : PeriodPair} {φ : ℂ →+ W.toAffine.Point}
    (hk : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hx : ∀ z ∉ Λ.lattice, (φ z).xRep 0 = Λ.weierstrassP z - W.b₂ / 12) {a b : ℂ}
    (ha : a ∉ Λ.lattice) (hb : b ∉ Λ.lattice) (h : Λ.weierstrassP a = Λ.weierstrassP b) :
    a - b ∈ Λ.lattice ∨ a + b ∈ Λ.lattice := by
  have pa : φ a ≠ 0 := fun e => ha ((hk a).mp e)
  have pb : φ b ≠ 0 := fun e => hb ((hk b).mp e)
  have : (φ a).xRep = (φ b).xRep := by
    rw [w163658 pa, w163658 pb, hx a ha, hx b hb, h]
  rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this with e | e
  · left; rw [← hk, map_sub, e, sub_self]
  · right; rw [← hk, map_add, e, neg_add_cancel]

private lemma w119033 (Λ : PeriodPair) (α β : ℚ) {x : ℂ} (hx : x = α * Λ.ω₁ + β * Λ.ω₂)
    (h : ¬ (α.den = 1 ∧ β.den = 1)) : x ∉ Λ.lattice := by
  rw [hx]; exact PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.not.mpr h

private lemma w449733 {W : WeierstrassCurve ℂ} {Λ : PeriodPair} {φ : ℂ →+ W.toAffine.Point}
    (hk : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hx : ∀ z ∉ Λ.lattice, (φ z).xRep 0 = Λ.weierstrassP z - W.b₂ / 12) :
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2 := by
  have m1 := Λ.ω₁_mem_lattice
  have w066881 := Λ.ω₂_mem_lattice
  have n1 : Λ.ω₁ / 2 ∉ Λ.lattice := w119033 Λ (1 / 2) 0 (by push_cast; ring) (by norm_num)
  have w570428 : Λ.ω₂ / 2 ∉ Λ.lattice := w119033 Λ 0 (1 / 2) (by push_cast; ring) (by norm_num)
  have w074350 : (Λ.ω₁ + Λ.ω₂) / 2 ∉ Λ.lattice := w119033 Λ (1 / 2) (1 / 2) (by push_cast; ring) (by norm_num)
  refine w246770 (w928661 Λ _ (by rwa [mul_div_cancel₀ _ two_ne_zero]) n1)
    (w928661 Λ _ (by rwa [mul_div_cancel₀ _ two_ne_zero]) w570428)
    (w928661 Λ _ (by rw [mul_div_cancel₀ _ two_ne_zero]; exact add_mem m1 w066881) w074350) ?_ ?_ ?_
  · intro e
    rcases v288850 hk hx n1 w570428 e with h | h
    · exact w119033 Λ (1 / 2) (-1 / 2) (by push_cast; ring) (by norm_num) h
    · exact w119033 Λ (1 / 2) (1 / 2) (by push_cast; ring) (by norm_num) h
  · intro e
    rcases v288850 hk hx n1 w074350 e with h | h
    · exact w119033 Λ 0 (-1 / 2) (by push_cast; ring) (by norm_num) h
    · exact w119033 Λ 1 (1 / 2) (by push_cast; ring) (by norm_num) h
  · intro e
    rcases v288850 hk hx w570428 w074350 e with h | h
    · exact w119033 Λ (-1 / 2) 0 (by push_cast; ring) (by norm_num) h
    · exact w119033 Λ (1 / 2) 1 (by push_cast; ring) (by norm_num) h

private lemma w587973 {R X M y : ℝ} (w966046 : 0 ≤ X) (hXR : X ≤ R) (hR : R ^ 2 ≤ 16900 * M)
    (hM : 1 ≤ M) (hy0 : 0 ≤ y)
    (h : 1 ≤ y → (6 : ℝ) ^ 12 / 2 ≤ (6 * (4 * R + 300 * (y ^ 2 + 1 / 4) * X) ^ 2 + 54 * M) *
      (10 ^ 4 * X ^ 2 * Real.exp (-π * y)) ^ 2) :
    (y ^ 2 + 1 / 4) * X ≤ 3 * 10 ^ 5 * M := by
  have w221876 : 0 ≤ R := w966046.trans hXR
  have hX2 : X ^ 2 ≤ 16900 * M := (pow_le_pow_left₀ w966046 hXR 2).trans hR
  rcases lt_or_ge y 1 with hy | hy
  · have hR1 : R ≤ 130 * M :=
      (pow_le_pow_iff_left₀ w221876 (by positivity) two_ne_zero).mp (by nlinarith)
    have : y ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set T := y ^ 2 + 1 / 4 with hT
  have w404670 : 0 ≤ T := by positivity
  have w083031 : T ≤ 5 / 4 * y ^ 2 := by nlinarith
  have w159705 : 1 ≤ y ^ 4 := one_le_pow₀ hy
  have w944431 : T ^ 2 ≤ 25 / 16 * y ^ 4 := by nlinarith [pow_le_pow_left₀ w404670 w083031 2]
  have w018205 : (T * X) ^ 2 ≤ 25 / 16 * y ^ 4 * (16900 * M) := by
    rw [mul_pow]; exact mul_le_mul w944431 hX2 (by positivity) (by positivity)
  have hS : 6 * (4 * R + 300 * T * X) ^ 2 + 54 * M ≤ 3 * 10 ^ 10 * y ^ 4 * M := by
    have : (4 * R + 300 * T * X) ^ 2 ≤ 32 * R ^ 2 + 180000 * (T * X) ^ 2 := by
      nlinarith [sq_nonneg (4 * R - 300 * T * X)]
    nlinarith
  set q := Real.exp (-π * y) with hq
  have w284504 : X ^ 4 ≤ (16900 * M) ^ 2 := by
    calc X ^ 4 = (X ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hX2 2
  have w911673 : (6 : ℝ) ^ 12 / 2 ≤ 3 * 10 ^ 10 * y ^ 4 * M * (10 ^ 8 * (16900 * M) ^ 2) * q ^ 2 := by
    calc (6 : ℝ) ^ 12 / 2 ≤ _ := h hy
      _ = (6 * (4 * R + 300 * T * X) ^ 2 + 54 * M) * (10 ^ 8 * X ^ 4) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have w354342 : (6 * y) ^ 16 / (Nat.factorial 16 : ℝ) * q ^ 2 ≤ 1 := by
    have e1 := Real.pow_div_factorial_le_exp (6 * y) (by positivity) 16
    have e2 : Real.exp (6 * y) ≤ Real.exp (2 * π * y) := Real.exp_le_exp.mpr (by nlinarith [pi_gt_three])
    have w694113 : Real.exp (2 * π * y) * q ^ 2 = 1 := by
      rw [hq, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 2 * π * y + -π * y + -π * y = 0 by ring, Real.exp_zero]
    calc (6 * y) ^ 16 / (Nat.factorial 16 : ℝ) * q ^ 2 ≤ Real.exp (2 * π * y) * q ^ 2 := by gcongr; linarith
      _ = 1 := w694113
  set C : ℝ := 3 * 10 ^ 10 * (10 ^ 8 * 16900 ^ 2) with hC
  have h7 : (6 : ℝ) ^ 12 / 2 * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ)) ≤ C * y ^ 4 * M ^ 3 := by
    calc (6 : ℝ) ^ 12 / 2 * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ))
        ≤ (C * y ^ 4 * M ^ 3 * q ^ 2) * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ)) := by
          gcongr; rw [hC]; linarith [w911673]
      _ = C * y ^ 4 * M ^ 3 * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ) * q ^ 2) := by ring
      _ ≤ C * y ^ 4 * M ^ 3 * 1 := by gcongr
      _ = _ := mul_one _
  have w376869 : y ^ 4 * ((6 : ℝ) ^ 28 / (2 * Nat.factorial 16) * (y ^ 4) ^ 3) ≤
      y ^ 4 * ((6 : ℝ) ^ 28 / (2 * Nat.factorial 16) * (2 * 10 ^ 6 * M) ^ 3) := by
    have hk : C ≤ (6 : ℝ) ^ 28 / (2 * Nat.factorial 16) * (2 * 10 ^ 6) ^ 3 := by
      rw [hC]; norm_num [Nat.factorial]
    calc y ^ 4 * ((6 : ℝ) ^ 28 / (2 * Nat.factorial 16) * (y ^ 4) ^ 3)
        = (6 : ℝ) ^ 12 / 2 * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ)) := by ring
      _ ≤ C * y ^ 4 * M ^ 3 := h7
      _ ≤ _ := by
        have : 0 ≤ y ^ 4 * M ^ 3 := by positivity
        nlinarith
  have w004267 : (y ^ 4) ^ 3 ≤ (2 * 10 ^ 6 * M) ^ 3 := by
    have := le_of_mul_le_mul_left w376869 (by positivity)
    exact le_of_mul_le_mul_left this (by positivity)
  have w754179 : y ^ 4 ≤ 2 * 10 ^ 6 * M :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp w004267
  have w206190 : (T * X) ^ 2 ≤ (3 * 10 ^ 5 * M) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp w206190

private lemma w633193 {Λ : PeriodPair} {r : ℝ} (hr : ∀ ω ∈ Λ.lattice, ω ≠ 0 → r ≤ ‖ω‖) {k : ℕ}
    (hk : 1 ≤ k) {w : ℂ} (hw : w ∉ Λ.lattice) (w368782 : (k : ℂ) * w ∈ Λ.lattice) :
    ∀ ω ∈ Λ.lattice, r / k ≤ ‖w - ω‖ := by
  intro ω hω
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have hmem : (k : ℂ) * (w - ω) ∈ Λ.lattice := by
    rw [mul_sub]
    refine sub_mem w368782 ?_
    simpa [nsmul_eq_mul] using Λ.lattice.nsmul_mem hω k
  have w713276 : (k : ℂ) * (w - ω) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) ?_
    intro e; rw [sub_eq_zero] at e; exact hw (e ▸ hω)
  have := hr _ hmem w713276
  rw [norm_mul, Complex.norm_natCast] at this
  rw [div_le_iff₀ w532320]; linarith

theorem w400609 : w293751 := by
  intro hU hA hS hL hD c₄ c₆ x y m hxy hc hm hP
  set W : WeierstrassCurve ℂ := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩ with hW
  set M := max 1 ‖c₄‖ with w357003
  have hM : 1 ≤ M := le_max_left _ _
  have w065283 : ‖c₄‖ ≤ M := le_max_right _ _
  have hb2 : W.b₂ = 0 := by simp [hW, WeierstrassCurve.b₂]
  have w148312 : W.c₄ = 1296 * c₄ := by
    simp [hW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have w899955 : W.c₆ = 46656 * c₆ := by
    simp [hW, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]; ring
  have w582633 : W.Δ = 6 ^ 12 := by
    simp [hW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    linear_combination 1259712 * hc
  obtain ⟨L, w676101⟩ := hU W (by rw [w582633]; norm_num)
  obtain ⟨Λ, w336742, w418967⟩ := w453894 L
  have w961707 : w266749 W Λ := by
    unfold w266749 PeriodPair.g₂ PeriodPair.g₃ at *; rw [w796638 w336742]; exact w676101
  have hg2 : Λ.g₂ = 108 * c₄ := by rw [w961707.1, w148312]; ring
  have hg3 : Λ.g₃ = 216 * c₆ := by rw [w961707.2, w899955]; ring
  have hdisc : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 := by
    rw [hg2, hg3]; linear_combination 1259712 * hc
  obtain ⟨φ, hsurj, hk, hx⟩ := hA W Λ w961707
  obtain ⟨z, hz⟩ := hsurj (.some x y hxy)
  have w811480 : z ∉ Λ.lattice := by
    intro h; rw [← hk, hz] at h; exact WeierstrassCurve.Affine.Point.some_ne_zero hxy h
  have w917482 : (m : ℂ) * z ∈ Λ.lattice := by
    rw [← hk, ← nsmul_eq_mul, map_nsmul, hz, hP]
  have hxz : x = Λ.weierstrassP z := by
    have := hx z w811480; rw [hz, hb2] at this; simpa using this
  set s := w019674 W with w039754
  have hs1 : s ≤ 6 ^ 12 * 1729 * M ^ 3 := by
    have w911673 : ‖c₆‖ ^ 2 ≤ 1729 * M ^ 3 := by
      have e : c₆ ^ 2 = c₄ ^ 3 - 1728 := by linear_combination -hc
      have : ‖c₆‖ ^ 2 = ‖c₄ ^ 3 - 1728‖ := by rw [← e, norm_pow]
      rw [this]
      have h3 : ‖c₄‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) w065283 3
      have : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM
      calc ‖c₄ ^ 3 - 1728‖ ≤ ‖c₄ ^ 3‖ + ‖(1728 : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_pow]; norm_num; linarith
    rw [w039754, w019674, w148312, w899955, norm_mul, norm_mul, mul_pow, mul_pow]
    have h3 : ‖c₄‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) w065283 3
    have : (0 : ℝ) ≤ M ^ 3 := by positivity
    refine max_le ?_ ?_ <;> norm_num <;> nlinarith
  have hs0 : 0 < s := by
    rw [w039754, w019674]
    rcases eq_or_ne c₄ 0 with h0 | h0
    · have : c₆ ≠ 0 := by rintro rfl; rw [h0] at hc; norm_num at hc
      exact lt_max_of_lt_right (pow_pos (norm_pos_iff.mpr (by rw [w899955]; exact mul_ne_zero (by norm_num) this)) 2)
    · exact lt_max_of_lt_left (pow_pos (norm_pos_iff.mpr (by rw [w148312]; exact mul_ne_zero (by norm_num) h0)) 3)
  set r := s ^ (-(1 / 12 : ℝ)) with w350856
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
  have w872473 : s = (r ^ 12)⁻¹ := by
    rw [w350856, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num; rw [Real.rpow_neg_one, inv_inv]
  have w968821 : ∀ ω ∈ Λ.lattice, ω ≠ 0 → r ≤ ‖ω‖ := hS W Λ w961707
  set R := (r ^ 2)⁻¹ with w726349
  have hR : R ^ 2 ≤ 16900 * M := by
    have : (R ^ 2) ^ 3 ≤ (16900 * M) ^ 3 := by
      rw [w726349, show ((r ^ 2)⁻¹ ^ 2) ^ 3 = (r ^ 12)⁻¹ by rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul],
        ← w872473]
      have : (0 : ℝ) ≤ M ^ 3 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
  have w411323 : R ≤ 130 * M :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp (by nlinarith)
  have w038838 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  set X := (‖Λ.ω₁‖ ^ 2)⁻¹ with w836095
  have hXR : X ≤ R := by
    have := w968821 _ Λ.ω₁_mem_lattice w038838
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le this 2)
  set τ := Λ.ω₂ / Λ.ω₁ with w357142
  have hτ : ‖τ‖ ^ 2 ≤ |τ.im| ^ 2 + 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    have := w418967.2; rw [← w357142] at this
    nlinarith [abs_le.mp this, sq_abs τ.re]
  have hbound : ∀ (k : ℕ) (w : ℂ), 1 ≤ k → w ∉ Λ.lattice → (k : ℂ) * w ∈ Λ.lattice →
      ‖Λ.weierstrassP w‖ ≤ k ^ 2 * R + 300 * (|τ.im| ^ 2 + 1 / 4) * X := by
    intro k w hk hw w368782
    have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
    have := (hL Λ w418967).1 w (r / k) (by positivity) (w633193 w968821 hk hw w368782)
    rw [← w357142] at this
    calc _ ≤ _ := this
      _ = k ^ 2 * R + 300 * ‖τ‖ ^ 2 * X := by rw [w726349, w836095]; field_simp
      _ ≤ _ := by gcongr
  have hx1 : ‖x‖ ≤ m ^ 2 * R + 300 * (|τ.im| ^ 2 + 1 / 4) * X := hxz ▸ hbound m z hm w811480 w917482
  have w018205 : (|τ.im| ^ 2 + 1 / 4) * X ≤ 3 * 10 ^ 5 * M := by
    refine w587973 (by positivity) hXR hR hM (abs_nonneg _) fun hy1 => ?_
    have w728137 := w449733 hk hx
    rw [hdisc] at w728137
    have hn := congrArg norm w728137
    rw [norm_mul, norm_mul] at hn
    have hB := (hD Λ).2 hy1
    have hi' : ((Λ.ω₁ + Λ.ω₂) / Λ.ω₁).im ≠ 0 := by
      rw [add_div, div_self w038838]; simpa using v136727 Λ
    set Λ' := w951001 Λ.ω₁ (Λ.ω₁ + Λ.ω₂) hi'
    have e1 : Λ'.ω₁ = Λ.ω₁ := rfl
    have e2 : Λ'.ω₂ = Λ.ω₁ + Λ.ω₂ := rfl
    have w827815 : Λ'.lattice = Λ.lattice := w681977 1 0 1 1 1 (by norm_num) (by norm_num)
      (by rw [e1]; push_cast; ring) (by rw [e2]; push_cast; ring)
    have hC := (hD Λ').2 (by rw [e1, e2, add_div, div_self w038838]; simpa using hy1)
    have w694113 : ((Λ.ω₁ + Λ.ω₂) / Λ.ω₁).im = τ.im := by rw [add_div, div_self w038838]; simp [w357142]
    rw [e1, e2, w126659 w827815, show Λ'.g₂ = Λ.g₂ by unfold PeriodPair.g₂; rw [w796638 w827815],
      w694113] at hC
    rw [← w357142] at hB
    set T := |τ.im| ^ 2 + 1 / 4 with w954161
    have hX2 : 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 = 10 ^ 4 * X ^ 2 := by
      rw [w836095, inv_pow, ← pow_mul, div_eq_mul_inv]
    rw [hX2] at hB hC
    have hA1 : ‖6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2‖ ≤ 6 * (4 * R + 300 * T * X) ^ 2 + 54 * M := by
      have he := hbound 2 (Λ.ω₁ / 2) (by norm_num)
        (w119033 Λ (1 / 2) 0 (by push_cast; ring) (by norm_num))
        (by push_cast; rw [mul_div_cancel₀ _ two_ne_zero]; exact Λ.ω₁_mem_lattice)
      push_cast at he
      have he0 := norm_nonneg (Λ.weierstrassP (Λ.ω₁ / 2))
      calc _ ≤ ‖6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2‖ + ‖Λ.g₂ / 2‖ := norm_sub_le _ _
        _ = 6 * ‖Λ.weierstrassP (Λ.ω₁ / 2)‖ ^ 2 + 54 * ‖c₄‖ := by
          rw [hg2, norm_mul, norm_pow, norm_div, norm_mul]; norm_num; ring
        _ ≤ _ := by
          have h4 : ‖Λ.weierstrassP (Λ.ω₁ / 2)‖ ^ 2 ≤ (4 * R + 300 * T * X) ^ 2 :=
            pow_le_pow_left₀ he0 (by linarith) 2
          linarith
    have w307765 : 0 ≤ 10 ^ 4 * X ^ 2 * Real.exp (-π * |τ.im|) := by positivity
    have hS0 : 0 ≤ 6 * (4 * R + 300 * T * X) ^ 2 + 54 * M := by
      have := sq_nonneg (4 * R + 300 * T * X); linarith
    have w623346 : (6 : ℝ) ^ 12 / 2 = ‖6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2‖ *
        ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ *
        ‖6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2‖ := by
      rw [hn]; simp [norm_pow]
    rw [w623346]
    calc _ ≤ (6 * (4 * R + 300 * T * X) ^ 2 + 54 * M) * (10 ^ 4 * X ^ 2 * Real.exp (-π * |τ.im|)) *
          (10 ^ 4 * X ^ 2 * Real.exp (-π * |τ.im|)) :=
        mul_le_mul (mul_le_mul hA1 hB (norm_nonneg _) hS0) hC (norm_nonneg _) (mul_nonneg hS0 w307765)
      _ = _ := by ring
  have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
  calc ‖x‖ ≤ _ := hx1
    _ ≤ m ^ 2 * (130 * M) + 300 * (3 * 10 ^ 5 * M) := by
      nlinarith [mul_le_mul_of_nonneg_left w411323 (sq_nonneg (m : ℝ)), w018205]
    _ ≤ 10 ^ 9 * m ^ 2 * M := by nlinarith

end w387988.w875162
