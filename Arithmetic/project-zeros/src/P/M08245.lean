module
public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w441653.w015051

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem w226142 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (w908345 w402844 w066321 c : ℕ) (B : ℝ)
    (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p : R.supp,
      (R.L' p).w646443 * (R.L' p).g.η + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * (R.L' p).g.η) ≤
        8 * w231743.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have w000881 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp w000881
  refine ⟨x₀, ?_⟩
  intro w908345 w402844 w066321 c B w231743 R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ w231743.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ w231743.x := by linarith
  have hxpos : 0 < w231743.x := by linarith
  have w922451 : 2 ≤ Real.log w231743.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.w128842
  have w702812 : (1 : ℝ) ≤ cH := by exact_mod_cast R.w146648
  set w153377 : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with w084730
  set w094225 : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have w409957 : 0 ≤ |w094225| * Real.log w231743.x := mul_nonneg (abs_nonneg _) (by linarith)
  have w637417 : 0 ≤ |w153377| * Real.log w231743.x := mul_nonneg (abs_nonneg _) (by linarith)
  have w065921 : 3 * (|w153377| * Real.log w231743.x) + |w094225| * Real.log w231743.x + 3 ≤ w231743.x := by
    have e : (3 * |w153377| + |w094225|) * Real.log w231743.x = 3 * (|w153377| * Real.log w231743.x) + |w094225| * Real.log w231743.x := by ring
    linarith
  intro p
  have w276848 : (R.L' p).N₁ = ⌈w231743.x ^ (2 * (a + 30))⌉₊ := R.w968816 p.1 p.2
  have w094064 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * w231743.x ^ (a + 30)⌉₊ := R.w067251 p.1 p.2
  have w113729 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).w484530
  have w000213 : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).w646443 := (R.L' p).w749008
  have w354342 : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).w419725
  have w000845 : (R.L' p).w348346 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have w322517 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).w477225
  have w258957 : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).w132638
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set w374330 : ℝ := ((R.L' p).w646443 : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with w978582
  set t : ℝ := w231743.x ^ (a + 30) with ht
  have w011633 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have w117014 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := w113729 ▸ w011633
    exact pos_of_mul_pos_right h0 (by positivity)
  have w074495 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, w094064]; exact Nat.le_ceil _
  have w239761 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left w074495 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← w113729]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h w011633
  have w636564 : w231743.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : w231743.x ^ ((60 : ℕ) : ℝ) ≤ w231743.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, w276848]
    exact h1.trans (Nat.le_ceil _)
  have w491383 : w374330 * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * w374330 := by rw [w000213]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) w354342
    rw [Real.log_exp, hK] at h
    linarith
  have w247349 : 0 < R.Z := by linarith [R.w472339]
  have w985095 : Real.log R.Z ≤ |w094225| * Real.log w231743.x := by
    have h := Real.log_le_log w247349 R.w319990
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have w282177 : (0 : ℝ) < w231743.x ^ (27 : ℕ) := by positivity
  have w776793 : 0 < n1 := by linarith
  have w462571 : w231743.x * w231743.x ^ (27 : ℕ) ≤ w231743.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : w374330 * η * w231743.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : w374330 * η * n1 ≤ w231743.x := by linarith
    have h2 : w374330 * η * n1 * w231743.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 w282177.le]
    have h3 : w374330 * η * w231743.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 w776793
  have hu1 : 1 ≤ w231743.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have w513829 : (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * w231743.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ w231743.x ^ (a + 3))
    linarith
  have hut : w231743.x ^ (a + 3) * w231743.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).w348346 + 2 * η ≤ 2 * (n1 * η) := by
    rw [w000845]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left w117014.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * η) * w231743.x ^ (27 : ℕ) ≤ 4 := by
    have w308160 : 0 ≤ (R.L' p).w348346 + 2 * η := by
      rw [w000845]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) w117014.le
      linarith
    calc (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * η) * w231743.x ^ (27 : ℕ)
        ≤ (2 * w231743.x ^ (a + 3)) * (2 * (n1 * η)) * w231743.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (w231743.x ^ (a + 3) * w231743.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * w231743.x ^ (-27 : ℝ) = 8 / w231743.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ w282177]
  have e : (w374330 * η + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * η)) * w231743.x ^ (27 : ℕ) =
      w374330 * η * w231743.x ^ (27 : ℕ) + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * η) * w231743.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


theorem w785592 {x G w160042 I P w059037 r n : ℝ} (hx : 1 ≤ x) (w736210 : 0 ≤ G) (hG : 320 * G ≤ x) (w671926 : 0 ≤ w160042)
    (hI : 1 ≤ I) (hP0 : 0 < P) (hP : P ≤ 2 * I * x) (w664804 : 0 ≤ w059037) (w751357 : w059037 ≤ 10 * x ^ (-27 : ℝ))
    (hr0 : 0 ≤ r) (hr : r ≤ 2 * x ^ 2) (w143865 : 0 ≤ n) (hn : n ≤ 2 * x) :
    G * (r * n * w160042 * w059037) ≤ I * w160042 * x ^ (-8 : ℝ) / (4 * P) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x ^ (-27 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have w376869 : x ^ (-8 : ℝ) = x ^ (-27 : ℝ) * x ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  have hx2 : 0 ≤ 2 * x ^ 2 := by positivity
  have h1 : r * n ≤ (2 * x ^ 2) * (2 * x) := mul_le_mul hr hn w143865 hx2
  have h2 : r * n * w160042 ≤ (2 * x ^ 2) * (2 * x) * w160042 := mul_le_mul_of_nonneg_right h1 w671926
  have h3 : r * n * w160042 * w059037 ≤ (2 * x ^ 2) * (2 * x) * w160042 * (10 * x ^ (-27 : ℝ)) :=
    mul_le_mul h2 w751357 w664804 (mul_nonneg (mul_nonneg hx2 (by linarith)) w671926)
  have h4 : G * (r * n * w160042 * w059037) ≤ G * ((2 * x ^ 2) * (2 * x) * w160042 * (10 * x ^ (-27 : ℝ))) :=
    mul_le_mul_of_nonneg_left h3 w736210
  have hI0 : 0 < I := by linarith
  have hnum : 0 ≤ I * w160042 * x ^ (-8 : ℝ) := by
    rw [w376869]; exact mul_nonneg (mul_nonneg hI0.le w671926) (mul_nonneg hu0.le (pow_nonneg hx0.le _))
  have h5 : I * w160042 * x ^ (-8 : ℝ) / (8 * I * x) ≤ I * w160042 * x ^ (-8 : ℝ) / (4 * P) :=
    div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
  have w911673 : I * w160042 * x ^ (-8 : ℝ) / (8 * I * x) = w160042 * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    rw [w376869]
    field_simp
  have h7 : 320 * G * x ^ 3 ≤ x ^ 18 := by
    have w302414 : x ≤ x ^ 15 := le_self_pow₀ hx (by norm_num)
    calc 320 * G * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ x ^ 15 * x ^ 3 := mul_le_mul_of_nonneg_right w302414 (by positivity)
      _ = x ^ 18 := by ring
  have w020695 : 0 ≤ w160042 * x ^ (-27 : ℝ) := mul_nonneg w671926 hu0.le
  have w004267 := mul_le_mul_of_nonneg_left h7 w020695
  have w754179 : G * ((2 * x ^ 2) * (2 * x) * w160042 * (10 * x ^ (-27 : ℝ))) ≤ w160042 * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    nlinarith [w004267]
  linarith

end w920300.w441653.w015051

namespace w920300.w441653

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem v764192 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p ∈ R.w002556,
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((R.r' : ℝ) * w231743.sc.n * w231743.a₀ *
          (2 * ((R.L' p).N₁ * (R.L' p).g.η) * Real.log w231743.x + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).w348346 +
            (R.L' p).w646443 * (R.L' p).g.η)) ≤
        w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / (4 * (Fintype.card R.w558414 : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨x₁, hx₁⟩ := w015051.w226142 (L := L) β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ?_⟩
  have hlo : (fun x : ℝ => 3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have w000881 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧ 320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ x ∧
      3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2),
      Filter.eventually_ge_atTop (320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))] with x hx hx2 w895189
    refine ⟨hx2, w895189, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp w000881
  refine ⟨max x₁ x₂, ?_⟩
  intro w231743 R hx p hp
  obtain ⟨hxe, w895189, hxl⟩ := hx₂ _ (le_trans (le_max_right _ _) hx)
  have hb := hx₁ w908345 w402844 w066321 c B w231743 R (le_trans (le_max_left _ _) hx) p
  have hx3 : 3 ≤ w231743.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ w231743.x := by linarith
  have hxpos : 0 < w231743.x := by linarith
  have w163045 : 2 ≤ Real.log w231743.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have w377959 : Real.log w231743.x ≤ w231743.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have ha := R.w128842
  have w702812 : (1 : ℝ) ≤ cH := by exact_mod_cast R.w146648
  have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
  have w094064 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * w231743.x ^ (a + 30)⌉₊ := R.w067251 p.1 p.2
  have w113729 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).w484530
  have w322517 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).w477225
  have w011633 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have w117014 : 0 < (R.L' p).g.η := (R.L' p).g.w890138
  have w239761 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * w231743.x ^ (a + 30) ≤ 1 := by
    have w074495 : Real.log ((p.1.1.P : ℕ) : ℝ) * w231743.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [w094064]; exact Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left w074495
      (by positivity : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η)
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((p.1.1.P : ℕ) : ℝ) * w231743.x ^ (a + 30)) =
        ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * w231743.x ^ (a + 30) * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by
      rw [← w113729]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h w011633
  have w605702 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log w231743.x ≤ w231743.x ^ (-27 : ℝ) := by
    have w282177 : (0 : ℝ) < w231743.x ^ (27 : ℕ) := by positivity
    have w809874 : w231743.x ^ (28 : ℕ) ≤ w231743.x ^ (a + 30) := by
      have h1 : w231743.x ^ ((28 : ℕ) : ℝ) ≤ w231743.x ^ (a + 30) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
      rwa [Real.rpow_natCast] at h1
    have w548040 : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η := by positivity
    have hk : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log w231743.x * w231743.x ^ (27 : ℕ) ≤ 1 := by
      have e : w231743.x * w231743.x ^ (27 : ℕ) = w231743.x ^ (28 : ℕ) := by ring
      calc ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log w231743.x * w231743.x ^ (27 : ℕ)
          ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * w231743.x * w231743.x ^ (27 : ℕ) := by gcongr
        _ = ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * w231743.x ^ (28 : ℕ) := by rw [mul_assoc _ w231743.x, e]
        _ ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * w231743.x ^ (a + 30) := mul_le_mul_of_nonneg_left w809874 w548040
        _ ≤ 1 := w239761
    have w013030 : w231743.x ^ (-27 : ℝ) = (w231743.x ^ (27 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; norm_num
    rw [w013030, ← one_div, le_div_iff₀ w282177]
    exact hk
  have w632629 : (0 : ℝ) ≤ (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hlen0 : 0 ≤ (R.L' p).w348346 := by
    have e : (R.L' p).w348346 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
    rw [e]; exact mul_nonneg (by linarith) w117014.le
  have w664804 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log w231743.x +
      (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).w348346 + ((R.L' p).w646443 : ℝ) * (R.L' p).g.η := by
    have h1 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log w231743.x := by positivity
    have h2 : 0 ≤ (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).w348346 := mul_nonneg w632629 hlen0
    have h3 : 0 ≤ ((R.L' p).w646443 : ℝ) * (R.L' p).g.η := by positivity
    linarith
  have w751357 : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log w231743.x +
      (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).w348346 + ((R.L' p).w646443 : ℝ) * (R.L' p).g.η ≤
      10 * w231743.x ^ (-27 : ℝ) := by
    have w631130 : 0 ≤ (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := mul_nonneg w632629 (by linarith)
    have e : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log w231743.x =
        2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log w231743.x) := by ring
    have e2 : (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * (R.L' p).g.η) =
        (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).w348346 + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := by ring
    rw [e2] at hb
    rw [e]
    linarith
  have w857782 : (1 : ℝ) ≤ w231743.sc.T := by linarith [w231743.sc.w487912]
  have w420040 : 1 ≤ w231743.h := le_trans (one_le_pow₀ w857782) w231743.w370779.w712866
  have w671926 : 0 ≤ w231743.a₀ := by unfold w177254.a₀; positivity
  have hr : (R.r' : ℝ) ≤ 2 * w231743.x ^ 2 := by
    have w646872 : 1 ≤ w231743.h * w231743.sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
    have w206306 : 1 ≤ w231743.sc.lo := le_trans (one_le_pow₀ w646872) w231743.w370779.w406919
    have w190203 : (1 : ℝ) ≤ (R.q₀ : ℝ) := by exact_mod_cast R.w639599.one_lt.le
    have w543909 : (5 : ℝ) ≤ Q := by exact_mod_cast R.w201351
    have w891960 : (Q : ℝ) ^ R.r' ≤ w231743.q := by
      have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ w190203) (one_le_pow₀ w206306)
      have h2 : (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [← mul_assoc] at h2
      exact h2.trans R.w488351
    have w119461 : 1 ≤ Real.log Q := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have w332728 : (0 : ℝ) < Q := by linarith
    have h3 := Real.log_le_log (by positivity) w891960
    rw [Real.log_pow] at h3
    have h4 : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) w119461
    linarith [w231743.w141350]
  have hn : (w231743.sc.n : ℝ) ≤ 2 * w231743.x := by
    rw [w231743.w370779.n_eq]
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hcard : Fintype.card R.w558414 = w231743.N + w231743.I * R.v958648 := by
    simp [w497097.w558414, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have w729679 : (w231743.N : ℝ) ≤ w231743.I * w231743.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin w231743.N)))
      (t := (Finset.univ : Finset (Fin w231743.I))) (f := w231743.w683382) (fun _ _ => Finset.mem_univ _)
    have e : (w231743.N : ℝ) = ((Finset.univ : Finset (Fin w231743.N)).card : ℝ) := by simp
    rw [e, h]
    push_cast
    calc ∑ b : Fin w231743.I, ((Finset.univ.filter fun ν => w231743.w683382 ν = b).card : ℝ)
        ≤ ∑ _b : Fin w231743.I, w231743.x := Finset.sum_le_sum fun b _ => w231743.w335799 b
      _ = w231743.I * w231743.x := by simp
  have w446168 : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) w231743.w835297
  have w140021 : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.w309291
  have w760081 : 0 < R.w253013 := by unfold w497097.w253013; exact div_pos w446168 (by linarith)
  have w272514 : R.w253013 ≤ 1 / 10 := by
    unfold w497097.w253013
    have := div_le_self w446168.le w140021
    linarith [w231743.w551512]
  have w400209 : (1 : ℝ) ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have w937401 := R.w313123
  have w890949 := R.w993878
  have hxE : 0 < w231743.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := Real.rpow_pos_of_pos hxpos _
  have w395875 : 2 ≤ R.w388437 := by
    unfold w497097.w388437
    have h := Real.log_le_log hxE w937401
    rw [Real.log_rpow hxpos] at h
    nlinarith
  have w238581 : R.w388437 ≤ Real.log 2 + |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log w231743.x := by
    unfold w497097.w388437
    have w975906 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
    have h := Real.log_le_log w975906 w890949
    rw [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hxpos] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self ((a + 12) * (cH : ℝ) + 10 * (a + 8))) (by linarith : (0 : ℝ) ≤ Real.log w231743.x)
    linarith
  have hpc : (R.v958648 : ℝ) ≤ 3 * R.w388437 := by
    unfold w497097.v958648
    exact w672787 w760081 w272514 w395875
  have w984769 : 1 ≤ R.v958648 := by unfold w497097.v958648 w151171; omega
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have hP0 : (0 : ℝ) < (Fintype.card R.w558414 : ℝ) := by
    rw [hcard]
    have : 1 ≤ w231743.I * R.v958648 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := R.I_pos; omega) (by omega))
    exact_mod_cast (by omega : 0 < w231743.N + w231743.I * R.v958648)
  have hP : (Fintype.card R.w558414 : ℝ) ≤ 2 * w231743.I * w231743.x := by
    rw [hcard]
    push_cast
    have h3 : 3 * R.w388437 ≤ w231743.x := by linarith
    have : (w231743.I : ℝ) * R.v958648 ≤ w231743.I * w231743.x := mul_le_mul_of_nonneg_left (hpc.trans h3) (Nat.cast_nonneg _)
    linarith
  exact w015051.w785592 hx1 (Nat.cast_nonneg _) w895189 w671926 hI1 hP0 hP w664804 w751357 (Nat.cast_nonneg _) hr
    (Nat.cast_nonneg _) hn

end w920300.w441653

end
