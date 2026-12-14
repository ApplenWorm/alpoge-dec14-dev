module
public import P.M84485
public import P.M24525
public import P.M54223
public import P.M07362

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {Ω : Type}

private theorem w994416 (V : w084521 hT s d Ω) {δ M : ℝ} {C R A : ℕ} (hδ : 0 < δ)
    (hC : ∀ o (i j : Fin s.β.r), (w438057 (V.X o).F (V.J o)).size ((V.C o).a j - (V.C o).a i) ≤ C)
    (hM : V.w946033 ≤ M) (w221876 : 0 < R)
    (w205450 : 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) ≤ R * δ)
    (hA : 16 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * M / δ ≤ A) (o : Ω)
    (hsize : (V.X o).size ≤ δ / (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) / (d + 2) * V.J o) :
    ∃ U q : ℕ, (V.C o).w635257 (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with w910356
  have w730907 : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast w730907
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, w527052⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [w527052]; positivity
  rw [← w527052] at hsize
  obtain ⟨K, w347109⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [w347109]; positivity
  have hR : (0 : ℝ) < R := by exact_mod_cast w221876
  have w205450 : K ≤ R * D := by
    have hμ : (Fintype.card μ : ℝ) ≤ ((s.β.r * s.β.r : ℕ) : ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)
    rw [w347109, w527052, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card μ : ℝ) * (d * C) * (192 * n)
        ≤ 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * n) := by gcongr
      _ ≤ R * δ := w205450
  have hJ1 : 1 ≤ V.J o := V.v207317 o
  have w605702 := V.w205103 o
  generalize w087727 : V.J o = J at *
  have w298106 : 1 ≤ D / (d + 2) * J := (V.X o).w985024.trans hsize
  have hd : (0 : ℝ) < d := by
    have := w106695 (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have h2D : 2 * (D / (d + 2)) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hd.le hD.le]
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C * J := by
    intro m
    have h := w165395.mp (hC o m.1.1 m.1.2)
    rw [w087727, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with w169503
  obtain ⟨U, w416294, -, hUS, w874706, w120466⟩ :=
    hT.w343058 (V.X o).F μ y S' (d * (C : ℝ)) J R 1 w221876 one_pos hy0 hyh
  have hsum : ∑ w ∈ S', Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ d * (D / (d + 2)) * J := by
    refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _).trans ?_
    simp only [FinitePlace.maximalIdeal_mk]
    have hdisc : 0 ≤ Real.log |(discr (V.X o).F : ℝ)| := by
      apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero (V.X o).F)
    have w240261 := hsize
    simp only [w194980.size, w969218, (V.X o).finrank_eq] at w240261
    have hS : (∑ l ∈ (V.X o).S, Real.log (Ideal.absNorm l.asIdeal)) / d ≤ D / (d + 2) * J := by
      linarith
    rw [div_le_iff₀ hd] at hS
    linarith
  have w977939 : Real.log U ≤ δ * J / (64 * n) := by
    have h1 : 2 * Fintype.card μ * (d * (C : ℝ)) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR, ← w347109]
      linarith [mul_le_mul_of_nonneg_right w205450 w632629]
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right this w632629
    have h3 : Real.log 3 ≤ D * J := by
      have w977972 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [mul_le_mul_of_nonneg_right h2D w632629]
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [w527052]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at w120466
    linarith
  have w500537 : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have w667311 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have w673276 : 2 ≤ D * J := by
      linarith [mul_le_mul_of_nonneg_right h2D w632629]
    have w186339 : δ * J = 192 * n * (D * J) := by
      rw [w527052]; field_simp
    push_cast
    rw [w186339]
    linarith [mul_le_mul_of_nonneg_left w667311 hn.le, mul_le_mul_of_nonneg_left w673276 hn.le]
  obtain ⟨q, w423175, w775833, w273856, -⟩ := hT.w922607.2 (4 * n) δ J (by omega) w500537
  have w142431 : δ * J / (16 * n) ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos _) w775833
    rw [Real.log_exp] at this
    convert this using 2
    push_cast; ring
  refine ⟨U, q, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace (V.X o).F))
  refine
    { w738851 := ?_
      w176721 := w423175
      small := fun l hl => ?_
      w865349 := fun w i j hij => ?_
      pow_le := ?_
      w084376 := fun i => ?_
      w464261 := ?_ }
  · have h := (w874706 v).1
    rw [InfinitePlace.map_natCast] at h
    have : 1 < U := by exact_mod_cast h
    omega
  · obtain ⟨h1, h2⟩ := hUS _ (Finset.mem_image_of_mem _ hl)
    exact ⟨h1, fun i j hij => h2 ⟨(i, j), hij⟩⟩
  · have h := (w874706 w).2 ⟨(i, j), hij⟩
    rwa [InfinitePlace.map_natCast] at h
  · have h : 2 * (4 * n) = 8 * (8 * s.σ.g - 8) := by omega
    rw [← h]
    exact w273856
  · have hl := V.w885716 o i
    have w190203 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← Real.exp_log hl, ← Real.exp_log (pow_pos w190203 A), Real.log_pow, Real.exp_le_exp]
    have h1 : Real.log (V.lam o i) ≤ M * J :=
      (le_abs_self _).trans ((w605702 i).trans (mul_le_mul_of_nonneg_right hM (by linarith)))
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul hA w142431 h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem w084521.w841495.w991501 (hG : w767388 G) (hs : s.w841495 b) (hd : d ≤ b)
    {V : w084521 hT s d Ω} (hV : V.w841495 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ R A : ℕ, R ≤ w126701 G b ∧ A ≤ w126701 G b ∧ ∀ o, (w126701 G b : ℕ) * (V.X o).size ≤ V.J o →
      ∃ U q : ℕ, (V.C o).w635257 (V.lam o) ((m : ℝ)⁻¹ * V.J o) R A U q := by
  set n : ℕ := 8 * s.σ.g - 8 with w910356
  set r : ℕ := s.β.r with w125413
  have hg2 := s.σ.two_le
  have hgb := hs.model.w236986
  have w877478 : r ≤ b := hs.branch.values
  have hb2 : b + 2 ≤ G^[2] b := hG.v749740 (hG.v749740 (hG.v558824 0 le_rfl))
  set c : ℕ := G^[3] b with w215133
  have hc : 1000 * (b + 2) ≤ c := hG.v904578 (hG.w397981 b) hb2
  have h4 : c ^ 4 ≤ G^[4] b := hG.v049081 le_rfl (by omega)
  obtain ⟨R, w758988⟩ : ∃ R : ℕ, R = 384 * (r * r) * d * (2 * b + 1) * n * m + 1 := ⟨_, rfl⟩
  obtain ⟨A, w880115⟩ : ∃ A : ℕ, A = 16 * n * b * m := ⟨_, rfl⟩
  have w551013 : R ≤ w126701 G b := by
    have h7 : c ^ 7 ≤ G^[4] b := hG.v049081 le_rfl (by omega)
    refine hG.w033403 (n := 5) (by norm_num) (w758988 ▸ hG.v749740 (h7.trans' ?_))
    calc 384 * (r * r) * d * (2 * b + 1) * n * m ≤ c * (c * c) * c * c * c * c := by
          gcongr <;> omega
      _ = c ^ 7 := by ring
  have w010422 : A ≤ w126701 G b := by
    refine hG.w033403 (n := 4) (by norm_num) (w880115 ▸ h4.trans' ?_)
    calc 16 * n * b * m ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  have w729679 : 192 * n * m * (d + 2) ≤ w126701 G b := by
    refine hG.w033403 (n := 4) (by norm_num) (h4.trans' ?_)
    calc 192 * n * m * (d + 2) ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  refine ⟨R, A, w551013, w010422, fun o ho => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have w143865 : 0 < n := by omega
  refine w994416 V (C := b + b + 1) (M := b) (inv_pos.mpr hm0)
    (fun o i j => ((w438057 _ _).w736259 _ _).trans
      (by have := hV.w290048.value o i; have := hV.w290048.value o j; omega))
    hV.w946033 (by omega) ?_ ?_ o ?_
  · rw [le_mul_inv_iff₀ hm0, w758988]
    push_cast
    linarith
  · rw [div_inv_eq_mul, w880115]
    push_cast
    exact le_of_eq (by ring)
  · have hs0 : 0 ≤ (V.X o).size := zero_le_one.trans (V.X o).w985024
    have w128625 : 0 < 192 * n * m * (d + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) w143865) hm) (by omega)
    have hN : ((192 * n * m * (d + 2) : ℕ) : ℝ) ≤ (w126701 G b : ℕ) := by exact_mod_cast w729679
    have e : (m : ℝ)⁻¹ / (192 * n) / (d + 2) * V.J o = V.J o / ((192 * n * m * (d + 2) : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e, le_div_iff₀ (by exact_mod_cast w128625)]
    linarith [mul_le_mul_of_nonneg_right hN hs0]

end w439130.w250134
