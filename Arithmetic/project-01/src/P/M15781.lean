import P.M89658

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 NumberField v896959
open w439130.E (v936915 w931289)

variable {A : v166225} {n : ℕ}

private theorem w398817 (w869096 : w669826) (w389050 : w792634) (S : v501792 A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → v936915} {w : σ → 𝒜 → A.v129527}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.w710721 Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.w710721 Z w a y e' p' m' := by
  classical
  exact (w869096 S).mono h hm fun P hP hR =>
    (w389050 S P Z w a y e p hP hR).w305471 y e' p' (by simpa using he) hp

private theorem w702357 {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.v011500 R D y) (hD : D ≤ D') :
    A.v011500 R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

private theorem w096212 {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have w396826 : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) w396826

private theorem w804052 {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (w513829 : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have w632629 : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le w513829
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := w513829
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add w632629, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

private theorem w758621 {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (w513829 : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (w632629 : 0 ≤ J) : t ^ 49 ≤ J := by
  have w038255 : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have w294286 : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := w513829
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one w632629 (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) w038255]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := w294286
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J

private theorem w955557 {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 210 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 210 * Q ^ 3 * Q ^ 95 = 210 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (30 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 210 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 210 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU

private theorem w419648 {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (w573381 : 0 ≤ v) (w513829 : 0 ≤ J) (w336326 : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) :
    κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤
      a * κ * z + l / q ^ 90 * l * J := by
  have w190203 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have w755456 : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have w055263 : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) =
      l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤
      l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith

private theorem w292017 {q u v l J a : ℝ} (hq : 1 ≤ q) (hu : 1 ≤ u) (w573381 : v * q ^ 95 ≤ u)
    (w961853 : 0 ≤ v) (w513829 : 0 ≤ J) (ha : 0 ≤ a) :
    0 + ((1 : ℕ) : ℝ) * (l ^ 2 * (v * J) / u ^ 3) ≤ a + l / q ^ 90 * l * J := by
  have w190203 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h1 : l ^ 2 * (v * J) / u ^ 3 ≤ l ^ 2 * (v * J) / u :=
    div_le_div_of_nonneg_left (by positivity) hu0 (le_self_pow₀ hu (by norm_num))
  have h2 : l ^ 2 * (v * J) / u ≤ l ^ 2 * J / q ^ 95 := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    calc l ^ 2 * (v * J) * q ^ 95 = v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right w573381 hw
      _ = l ^ 2 * J * u := by ring
  have h3 : l ^ 2 * J / q ^ 95 ≤ l / q ^ 90 * l * J := by
    rw [show l / q ^ 90 * l * J = l ^ 2 * J / q ^ 90 by ring]
    exact div_le_div_of_nonneg_left hw (by positivity) (pow_le_pow_right₀ hq (by norm_num))
  simp only [Nat.cast_one, one_mul, zero_add]
  linarith

private theorem w539259 (j : Fin n) :
    (w308158 (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [w308158, Pi.single_apply, Fin.ext_iff]

theorem w999019 : w759941 := by
  intro w869096 w230033 w389050 w832024 w147444 w982678 w472908 w694619 w222996 A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := w472908 hP
  have hB := w694619 hP
  have hF := w222996 hP
  have hpb := w982678 hP
  have w951890 : 100 ≤ Q := hP.par.w118401.1
  have w293824 : n ≤ Q := hP.par.w118401.2.2.1
  have w134693 : 8 ≤ V := hP.par.w118401.2.2.2.1
  have w656565 : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have w793207 : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have w761847 : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast w951890
  have w094685 : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast w134693
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) w656565
    exact_mod_cast this
  have w721042 : (1 : ℝ) ≤ U := (one_le_pow₀ w094685).trans hU
  have hVU : (V : ℝ) * (Q : ℝ) ^ 95 ≤ U := by
    have : V * Q ^ 95 ≤ U := le_trans (by
      calc V * Q ^ 95 ≤ V * Q ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (by norm_num))
        _ = Q ^ 100 * V := by ring) w656565
    exact_mod_cast this
  have w317364 : 0 ≤ w740804 A.F := hP.par.size.2.1
  have w524057 : 0 ≤ w848556 A.F := (w230033 (F := A.F) 0 0).2.2.2.2.2.2.2.1
  have hfg : 0 ≤ w213190 A.F n := by unfold w213190; positivity
  have hsum : (Q : ℝ) ^ 100 * (w740804 A.F + w848556 A.F + w213190 A.F n) ≤ J :=
    hP.par.size.2.2.2
  have w632629 : 0 ≤ J := le_trans (mul_nonneg (by positivity) (by linarith)) hsum
  have w109469 : t ^ 49 ≤ J :=
    w758621 w721042 hP.par.w118401.2.2.2.2 hpb.1 hpb.2.1 w632629
  have w284934 : (100 : ℝ) ≤ t :=
    (hq.trans ((le_self_pow₀ w094685 (by norm_num)).trans hU)).trans
      ((le_self_pow₀ w721042 (by norm_num)).trans hP.par.w118401.2.2.2.2)
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w154188 : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ w721042 (by norm_num)
      _ ≤ t := hP.par.w118401.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ w038255 (by norm_num)
      _ ≤ J := w109469
  have w342257 : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ w038255 (by norm_num)
      _ ≤ J := w109469
  have w604821 : w848556 A.F ≤ J / (Q : ℝ) ^ 13 := by
    rw [le_div_iff₀ (by positivity)]
    calc w848556 A.F * (Q : ℝ) ^ 13 ≤ (w740804 A.F + w848556 A.F + w213190 A.F n) *
          (Q : ℝ) ^ 100 :=
          mul_le_mul (by linarith) (pow_le_pow_right₀ w094685 (by norm_num)) (by positivity)
            (by linarith)
      _ ≤ J := by linarith
  have w336326 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  refine ⟨fun b z j W hsize w651147 => ?_, fun Λ _ z hΛ => ?_⟩
  · have hoff : (fun I : Finset (Fin Ω.r) => z + v252340 (w997149 S Q V U j₀ J t Ω).x I) =
        fun _ => z := by
      funext I
      simp [v252340, w997149]
    have w893927 : w931289 W (fun _ : Finset (Fin Ω.r) => z) 0 := hoff ▸ w651147
    have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have w468052 : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans w293824
    cases b with
    | false =>
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have w623271 : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left w632629 (by norm_num) (hq.trans (le_self_pow₀ w094685 (by norm_num)))
      have w303112 : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left w632629 (by norm_num) (hq.trans (le_self_pow₀ w094685 (by norm_num)))
      have w028466 : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have w802658 : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have hxz : (w037123 S V U J t).x ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := by
        show t ^ 2 ≤ _
        have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
        nlinarith [sq_nonneg t]
      have w531031 : 4 * (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ≤
          (w037123 S V U J t).J := by
        show _ ≤ (V : ℝ) * J
        nlinarith
      have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (w037123 S V U J t).N := by
        show _ ≤ 2 ^ (U + 2)
        have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) w761847
        have h3 : 2 ≤ 2 ^ U :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
        rw [Fintype.card_finset, Fintype.card_fin, pow_add]
        omega
      set c : ℕ := ((j : ℕ) + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with w839225
      have hS := w147444 (w037123 S V U J t) hL G _ hF (fun I => (Ω.mon I : A.v129527))
        (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ⟨∅, Ω.one⟩ (fun I => Ω.le I) hcard
        hxz w531031 ((j : ℕ) + 1) hj
      unfold w140411.w564828 at hS
      rw [w539259] at hS
      obtain ⟨y, hy1, hy2⟩ := hS W w893927
      have w133564 : c * V * Q ^ 95 ≤ U :=
        w955557 w951890 hj w293824 (hP.par.count G.r G.r_le)
      have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast w133564
      have hcU : (c : ℝ) ≤ U := by
        have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 :=
          one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ w094685)
        have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        linarith
      have w748074 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast w293824) 5
      have w543909 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ w094685
      have hX1 : (n : ℝ) ^ 5 * w740804 A.F + w848556 A.F + 2 * w213190 A.F n ≤
          3 * (Q : ℝ) ^ 5 * (w740804 A.F + w848556 A.F + w213190 A.F n) := by
        have h1 := mul_le_mul_of_nonneg_right w748074 w317364
        have h2 := le_mul_of_one_le_left w524057 w543909
        have h3 := le_mul_of_one_le_left hfg w543909
        have h4 : 0 ≤ (Q : ℝ) ^ 5 * w740804 A.F := by positivity
        rw [show 3 * (Q : ℝ) ^ 5 * (w740804 A.F + w848556 A.F + w213190 A.F n) =
          3 * ((Q : ℝ) ^ 5 * w740804 A.F) + 3 * ((Q : ℝ) ^ 5 * w848556 A.F) +
            3 * ((Q : ℝ) ^ 5 * w213190 A.F n) by ring]
        linarith
      have hX : ((n : ℝ) ^ 5 * w740804 A.F + w848556 A.F + 2 * w213190 A.F n) *
          (Q : ℝ) ^ 95 ≤ 3 * J :=
        calc ((n : ℝ) ^ 5 * w740804 A.F + w848556 A.F + 2 * w213190 A.F n) * (Q : ℝ) ^ 95
            ≤ 3 * (Q : ℝ) ^ 5 * (w740804 A.F + w848556 A.F + w213190 A.F n) *
              (Q : ℝ) ^ 95 := by gcongr
          _ = 3 * ((Q : ℝ) ^ 100 * (w740804 A.F + w848556 A.F + w213190 A.F n)) := by
              ring
          _ ≤ 3 * J := by linarith
      refine ⟨y, w702357 hy1 ?_, ?_⟩
      · have key := w419648 (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J)
          (κ := S.κ) (c := c) (a := ((j : ℕ) : ℝ) + 1)
          (z := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13))
          (X := (n : ℝ) ^ 5 * w740804 A.F + w848556 A.F + 2 * w213190 A.F n)
          hq w721042 hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) w632629 w336326 hL.lam.2.2 ha0 w468052 hX
        rw [Nat.cast_succ]
        exact key
      · exact w398817 w869096 w389050 S hy2 (w096212 w094685 hU (NNReal.coe_nonneg _) hcU)
          le_rfl (w804052 w094685 hU w154188 hcU)
    | true =>
      have hz : z = t ^ 2 := hsize
      subst hz
      have hb := (w832024 _ hL).1 (t ^ 2) le_rfl (hB _ (Finset.mem_insert_self _ _)) j
      have hc := (((w832024 _ hL).2 (fun _ : Unit => t ^ 2) (fun _ _ : Unit => (1 : A.v129527))).2 _ _ _
        hb).2.2 (fun _ : Unit => (∅ : Finset (Fin Ω.r))) (fun _ => t ^ 2)
        (fun _ : Unit => (w997149 S Q V U j₀ J t Ω).row true) (fun _ _ _ => rfl) rfl (fun _ v => by
          simp only [v489398, v479324.row]
          change (∑ x : Finset (Fin Ω.r), (if x = ∅ then (1 : A.v129527) else 0) * (v x : A.v129527)) = _
          simp)
      obtain ⟨y, hy1, hy2⟩ := hc W w893927
      refine ⟨y, w702357 hy1 ?_, w398817 w869096 w389050 S hy2 ?_ le_rfl ?_⟩
      · exact w292017 w094685 w721042 hVU (by linarith) w632629
          (mul_nonneg (mul_nonneg ha0 w336326) (sq_nonneg t))
      · exact w096212 w094685 hU (NNReal.coe_nonneg _)
          (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using w721042)
      · exact w804052 w094685 hU w154188 (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using w721042)
  · refine ⟨1, fun l => (Ω.w986325 (z l)).choose, one_ne_zero, ?_, fun l => ?_⟩
    · have := (w230033 (F := A.F) 0 0).2.2.2.2.2.2.1 1 J w632629 (by simpa using Real.one_le_exp w632629)
      simp only [Int.cast_one] at this
      exact this
    · obtain ⟨h1, h2, h3⟩ := (Ω.w986325 (z l)).choose_spec
      refine ⟨by rw [one_mul]; exact h1, h2, fun I => (h3 I).trans ?_⟩
      gcongr
      exact w604821

end w439130.w906888.w682013.v992012
