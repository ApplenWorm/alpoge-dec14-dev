module

public import P.M57269
public import P.M74750
public import P.M68632
public import P.M12591

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383

theorem w112591 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
    ∃ z : w231743.w.W.M.F, w231743.w.IsRat z (R.Z ^ 2) (w231743.I * w231743.h / 4) ∧ dist z (w948307 R X) ≤ w231743.x ^ (-12 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := w850613.w314849 hH β₀ A a K₀ Q cH
  refine ⟨c₁, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ w402844 w380836 w908345 w066321 c B
  refine ⟨max x₁ (max 1 (40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5))),
    fun w231743 R hx X w698149 w073787 => ?_⟩
  haveI := w231743.w107780
  have hcol := hx₁ w231743 R (le_trans (le_max_left _ _) hx) X w698149 w073787
  have hx1 : (1 : ℝ) ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : 40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5) ≤ w231743.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have ha := R.w128842
  have w532320 : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by positivity
  rw [abs_of_nonneg w532320] at hxK
  set k : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hk
  set K : ℝ := 2 * k + 5 with hK
  have hK0 : 0 < K := by positivity
  have hx0 : 0 < w231743.x := by linarith
  have hpc : (R.v958648 : ℝ) ≤ 2 * k * w231743.x + 4 := R.w550935 w532320 hx1 R.w993878
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have w682630 : (1 : ℝ) ≤ w231743.x ^ a := Real.one_le_rpow hx1 ha
  have hxa : w231743.x ^ (a + 1) = w231743.x ^ a * w231743.x := Real.rpow_add_one hx0.ne' a
  have hN : ((w231743.I * R.v958648 + 1 : ℕ) : ℝ) ≤ K * w231743.x ^ (a + 1) := by
    push_cast
    rw [hxa]
    have hp : (R.v958648 : ℝ) ≤ (2 * k + 4) * w231743.x := by nlinarith
    have h1 := mul_le_mul w231743.w420302 hp (Nat.cast_nonneg _) (by positivity)
    have h2 : 1 ≤ w231743.x ^ a * w231743.x := one_le_mul_of_one_le_of_one_le w682630 hx1
    nlinarith [h1, h2]
  have hN1 : (1 : ℝ) ≤ ((w231743.I * R.v958648 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hR1 : (1 : ℝ) ≤ w231743.x ^ ((a + 12) * (cH + 1)) := Real.one_le_rpow hx1 (by positivity)
  have w931850 : w231743.x ^ (4 * (a + 30) + k) ≤ R.Z := by
    have w190203 : w231743.x ^ k ≤ (R.q₀ : ℝ) := R.w313123
    have w094685 : (1 : ℝ) ≤ R.q₀ := le_trans (Real.one_le_rpow hx1 w532320) w190203
    have hg : 10 * Fintype.card (L ≃ₐ[ℚ] L) ≠ 0 := by positivity
    have w985840 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ w094685 hg
    calc w231743.x ^ (4 * (a + 30) + k) = w231743.x ^ (4 * (a + 30)) * w231743.x ^ k := Real.rpow_add hx0 _ _
      _ ≤ w231743.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
          gcongr
          exact w190203.trans w985840
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.w357577
  have hS : ((w231743.I * R.v958648 + 1 : ℕ) : ℝ) * (w231743.x ^ ((a + 12) * (cH + 1)) + 2) ≤
      3 * K * w231743.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
    rw [Real.rpow_add hx0]
    have h3 : w231743.x ^ ((a + 12) * (cH + 1)) + 2 ≤ 3 * w231743.x ^ ((a + 12) * (cH + 1)) := by linarith
    calc ((w231743.I * R.v958648 + 1 : ℕ) : ℝ) * (w231743.x ^ ((a + 12) * (cH + 1)) + 2)
        ≤ (K * w231743.x ^ (a + 1)) * (3 * w231743.x ^ ((a + 12) * (cH + 1))) :=
          mul_le_mul hN h3 (by positivity) (by positivity)
      _ = 3 * K * (w231743.x ^ ((a + 12) * (cH + 1)) * w231743.x ^ (a + 1)) := by ring
  have w400209 : (a + 12) * (cH + 1) + (a + 1) + 1 ≤ 4 * (a + 30) + k := by
    rw [hk]
    nlinarith
  have w109726 : 2 * (((w231743.I * R.v958648 + 1 : ℕ) : ℝ) * (w231743.x ^ ((a + 12) * (cH + 1)) + 2)) ≤ R.Z := by
    calc 2 * (((w231743.I * R.v958648 + 1 : ℕ) : ℝ) * (w231743.x ^ ((a + 12) * (cH + 1)) + 2))
        ≤ 6 * K * w231743.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by linarith
      _ ≤ w231743.x * w231743.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
          gcongr
          linarith
      _ = w231743.x ^ ((a + 12) * (cH + 1) + (a + 1) + 1) := by
          rw [Real.rpow_add_one hx0.ne']
          ring
      _ ≤ w231743.x ^ (4 * (a + 30) + k) := Real.rpow_le_rpow_of_exponent_le hx1 w400209
      _ ≤ R.Z := w931850
  have w610489 : (100 : ℝ) ≤ R.Z := R.w472339
  have w081952 : (1 : ℝ) ≤ R.Z := by linarith
  set N' : ℝ := ((w231743.I * R.v958648 + 1 : ℕ) : ℝ) with hN'
  set R₁ : ℝ := w231743.x ^ ((a + 12) * (cH + 1)) with hR₁
  set S : ℝ := N' * (R₁ + 2) with w677583
  set B₁ : ℝ := w231743.h * w231743.x ^ (-(10 * a + 70)) with hB₁
  set e₀ : ℝ := w231743.x ^ (-(2 * a + 20)) with he₀
  have w307323 : R.Z ^ 100 ≤ w231743.h :=
    le_trans (pow_le_pow_right₀ w081952 (by omega : 100 ≤ 10 * (w908345 + w066321) + 100)) R.w723118
  have w767044 : 0 ≤ w231743.h := le_trans (pow_nonneg (by linarith) _) w307323
  have w945647 : 16 * R.Z ^ 4 ≤ w231743.h := by
    have w796075 : (16 : ℝ) ≤ R.Z ^ 96 := le_trans (by linarith) (le_self_pow₀ w081952 (by norm_num))
    have : 16 * R.Z ^ 4 ≤ R.Z ^ 100 := by
      calc 16 * R.Z ^ 4 ≤ R.Z ^ 96 * R.Z ^ 4 := mul_le_mul_of_nonneg_right w796075 (by positivity)
        _ = R.Z ^ 100 := by ring
    linarith
  have w595136 : 0 ≤ N' := by linarith
  have hS0 : 0 < S := by positivity
  have w790653 : N' ≤ S := le_mul_of_one_le_right w595136 (by linarith)
  have w329909 : S ≤ R.Z := by linarith
  have w336675 : (1 : ℝ) ≤ w231743.w.w809109 := le_trans (by norm_num) w231743.w.w949725.hundred
  have w208064 : w231743.w.w809109 ≤ R.Z := le_trans (le_self_pow₀ w336675 (by norm_num)) R.w490487
  have hxe : w231743.x ^ (2 * a + 20) ≤ R.Z :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) w931850
  have w463900 : Real.log (2 * S / e₀) ≤ 2 * R.Z := by
    have w157548 : 2 * S / e₀ = 2 * S * w231743.x ^ (2 * a + 20) := by
      rw [he₀, Real.rpow_neg hx0.le, div_inv_eq_mul]
    rw [w157548]
    have hpos : 0 < 2 * S * w231743.x ^ (2 * a + 20) := by positivity
    calc Real.log (2 * S * w231743.x ^ (2 * a + 20)) ≤ Real.log (R.Z * R.Z) :=
          Real.log_le_log hpos (mul_le_mul w109726 hxe (by positivity) (by linarith))
      _ = Real.log R.Z + Real.log R.Z := Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * R.Z := by
          have := Real.log_le_sub_one_of_pos (show 0 < R.Z by linarith)
          linarith
  have w404854 : w231743.w.w809109 * N' * S * Real.log (2 * S / e₀) ≤ 2 * R.Z ^ 4 := by
    have w205741 : 0 ≤ w231743.w.w809109 * N' * S := mul_nonneg (mul_nonneg (by linarith) w595136) hS0.le
    have w809279 : w231743.w.w809109 * N' * S ≤ R.Z * R.Z * R.Z :=
      mul_le_mul (mul_le_mul w208064 (w790653.trans w329909) w595136 (by linarith)) w329909 hS0.le (by positivity)
    calc w231743.w.w809109 * N' * S * Real.log (2 * S / e₀) ≤ w231743.w.w809109 * N' * S * (2 * R.Z) :=
          mul_le_mul_of_nonneg_left w463900 w205741
      _ ≤ R.Z * R.Z * R.Z * (2 * R.Z) := mul_le_mul_of_nonneg_right w809279 (by linarith)
      _ = 2 * R.Z ^ 4 := by ring
  have hNB : N' * B₁ ≤ w231743.h / 8 := by
    have hxm : w231743.x ^ (a + 1) * w231743.x ^ (-(10 * a + 70)) ≤ w231743.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hKx : K * w231743.x⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]
      linarith
    calc N' * B₁ ≤ (K * w231743.x ^ (a + 1)) * (w231743.h * w231743.x ^ (-(10 * a + 70))) :=
          mul_le_mul_of_nonneg_right hN (mul_nonneg w767044 (Real.rpow_nonneg hx0.le _))
      _ = w231743.h * (K * (w231743.x ^ (a + 1) * w231743.x ^ (-(10 * a + 70)))) := by ring
      _ ≤ w231743.h * (K * w231743.x⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxm hK0.le) w767044
      _ ≤ w231743.h * (1 / 8) := mul_le_mul_of_nonneg_left hKx w767044
      _ = w231743.h / 8 := by ring
  have hH : N' * B₁ + w231743.w.w809109 * N' * S * Real.log (2 * S / e₀) ≤ w231743.I * w231743.h / 4 := by
    have : w231743.h / 4 ≤ w231743.I * w231743.h / 4 := by nlinarith
    linarith
  have he0 : 0 < e₀ := Real.rpow_pos_of_pos hx0 _
  have w762097 : e₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have w032394 : 20 * N' * e₀ ≤ w231743.x ^ (-12 : ℝ) := by
    have w298240 : w231743.x ^ (a + 1) * w231743.x ^ (-(2 * a + 20)) ≤ w231743.x ^ (-12 : ℝ) * w231743.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have w739633 : 20 * K * w231743.x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hx0]
      linarith
    have hx12 : 0 ≤ w231743.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
    calc 20 * N' * e₀ ≤ 20 * (K * w231743.x ^ (a + 1)) * w231743.x ^ (-(2 * a + 20)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) he0.le
      _ = 20 * K * (w231743.x ^ (a + 1) * w231743.x ^ (-(2 * a + 20))) := by ring
      _ ≤ 20 * K * (w231743.x ^ (-12 : ℝ) * w231743.x⁻¹) := mul_le_mul_of_nonneg_left w298240 (by positivity)
      _ = w231743.x ^ (-12 : ℝ) * (20 * K * w231743.x⁻¹) := by ring
      _ ≤ w231743.x ^ (-12 : ℝ) * 1 := mul_le_mul_of_nonneg_left w739633 hx12
      _ = w231743.x ^ (-12 : ℝ) := mul_one _
  have w783885 : ∀ V : ℝ, ∃ e₁ : ℝ, 0 < e₁ ∧ V / e₁ ^ 3 ≤ w231743.sc.ω.Λ := by
    intro V
    have hΛ := w231743.sc.ω.w077387
    refine ⟨max 1 (|V| / w231743.sc.ω.Λ), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have he1 : (1 : ℝ) ≤ max 1 (|V| / w231743.sc.ω.Λ) := le_max_left _ _
    have w166399 : max 1 (|V| / w231743.sc.ω.Λ) ≤ max 1 (|V| / w231743.sc.ω.Λ) ^ 3 := le_self_pow₀ he1 (by norm_num)
    have w790689 : |V| ≤ w231743.sc.ω.Λ * max 1 (|V| / w231743.sc.ω.Λ) := by
      have := le_max_right 1 (|V| / w231743.sc.ω.Λ)
      rw [div_le_iff₀ hΛ] at this
      linarith
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    have := mul_le_mul_of_nonneg_left w166399 hΛ.le
    linarith [le_abs_self V]
  obtain ⟨e₁, he₁, hΛ⟩ := w783885 ((Fintype.card w231743.w.D : ℝ) *
    (8 * S * N' ^ 3 * (N' * B₁ + w231743.w.w809109 * N' * S * Real.log (2 * S / e₀))))
  obtain ⟨⟨z, hz, w441784⟩, -⟩ := w231743.w.w250156 (Finset.univ : Finset (Fin w231743.I × Fin R.v958648))
    (N := w231743.I * R.v958648 + 1) (by simp) (Nat.le_add_left 1 _)
    (fun bi => R.ℛ.w293067 (w342988 w231743.a₀ (R.S (.inr bi))) w231743.q (X (.inr bi))) (fun _ => 1) w231743.sc.ω
    w231743.w370779.w294370.2.1 (R₀ := R₁) (B₀ := B₁) (e₀ := e₀) (e₁ := e₁) (S := S)
    (fun i _ => (hcol i).1) (fun i _ => (hcol i).2) (fun _ _ => le_rfl) hR1
    (mul_nonneg w767044 (Real.rpow_nonneg hx0.le _)) he0 w762097 he₁ w677583 hΛ
  refine ⟨z, ⟨hz.fin, hz.mean, hz.range.mono (w109726.trans (le_self_pow₀ w081952 (by norm_num))), hz.ht.trans hH⟩, ?_⟩
  have hy : w948307 R X = w381257 Finset.univ fun bi : Fin w231743.I × Fin R.v958648 =>
      (1 : ℝ≥0) • R.ℛ.w293067 (w342988 w231743.a₀ (R.S (.inr bi))) w231743.q (X (.inr bi)) := by
    simp only [one_smul]
    rfl
  rw [hy]
  exact w441784.trans w032394

end w535383

end w920300

end
