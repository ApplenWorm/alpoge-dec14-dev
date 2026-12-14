module

public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w983551

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w483221 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (w908345 w402844 w066321 c : ℕ) (B : ℝ)
    (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ →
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
  have w556407 : 1 ≤ w153377 := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    linarith
  have w409957 : 0 ≤ |w094225| * Real.log w231743.x := mul_nonneg (abs_nonneg _) (by linarith)
  have w637417 : 0 ≤ |w153377| * Real.log w231743.x := mul_nonneg (abs_nonneg _) (by linarith)
  have w065921 : 3 * (|w153377| * Real.log w231743.x) + |w094225| * Real.log w231743.x + 3 ≤ w231743.x := by
    have e : (3 * |w153377| + |w094225|) * Real.log w231743.x = 3 * (|w153377| * Real.log w231743.x) + |w094225| * Real.log w231743.x := by ring
    linarith
  have w762708 : w231743.x ≤ R.q₀ := by
    have h1 : w231743.x ^ (1 : ℝ) ≤ w231743.x ^ w153377 := Real.rpow_le_rpow_of_exponent_le hx1 w556407
    rw [Real.rpow_one] at h1
    exact h1.trans R.w313123
  have w565925 : (0 : ℝ) < R.q₀ := by linarith
  have w142431 : 2 ≤ Real.log R.q₀ := w922451.trans (Real.log_le_log hxpos w762708)
  intro p hP
  have w276848 : (R.L' p).N₁ = ⌈w231743.x ^ (2 * (a + 30))⌉₊ := R.w968816 p.1 p.2
  have w094064 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * w231743.x ^ (a + 30)⌉₊ := R.w067251 p.1 p.2
  rw [hP] at w094064
  have w113729 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log R.q₀ := by
    rw [← hP]; exact (R.L' p).w484530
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
  have w011633 : 0 < Real.log R.q₀ := by linarith
  have w117014 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := w113729 ▸ w011633
    exact pos_of_mul_pos_right h0 (by positivity)
  have w074495 : Real.log R.q₀ * t ≤ m1 := by rw [hm1, w094064]; exact Nat.le_ceil _
  have w239761 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left w074495 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log R.q₀ * t) = n1 * η * t * Real.log R.q₀ := by ring
    have e2 : n1 * η * m1 = 1 * Real.log R.q₀ := by rw [← w113729]; ring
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

end w920300.w983551
