module

public import P.M26907
public import P.M95856

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w117123

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w174535 (C : ℝ) (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.log x ^ 3 ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (inv_pos.2 hC)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x₀ 0, fun x hx => ?_⟩
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hx0] at h1
  have h3 : Real.log x ^ 3 ≤ C⁻¹ * x := le_trans (le_abs_self _) h1
  calc C * Real.log x ^ 3 ≤ C * (C⁻¹ * x) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = x := by field_simp

theorem w926868 (sc : w816080) : sc.lo ≤ sc.Y := by
  have w713276 : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := sc.ω.w654244
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := w713276
  exact le_trans (sc.w694196 P hP).1 (sc.w694196 P hP).2

theorem w075905 {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ k = Real.exp (k * Real.log r) := by
  rw [Real.exp_nat_mul, Real.exp_log hr]

theorem w716042 {x ℓ D m n : ℝ} (hℓ : 1 ≤ ℓ) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (hm : m ≤ x * ℓ ^ 2 + 1) (hn : n ≤ x + 1) (w619423 : 100 * D * ℓ ^ 3 ≤ x) :
    20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) ≤ x ^ 2 := by
  have hxl : x ≤ x * ℓ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hℓ)
  have h1 : m + n + 1 ≤ 5 * (x * ℓ ^ 2) := by linarith
  have h2 : 0 ≤ D * ℓ := mul_nonneg hD (by linarith)
  calc 20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) = 20 * ((m + n + 1) * (D * ℓ)) := by ring
    _ ≤ 20 * (5 * (x * ℓ ^ 2) * (D * ℓ)) := by
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    _ = x * (100 * D * ℓ ^ 3) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left w619423 (by linarith)
    _ = x ^ 2 := by ring

theorem v632250 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      (∀ p : R.supp, (R.L' p).w450967 w231743.w246276 w231743.w246276 w231743.q ∧ (R.L' p).v886155 w231743.w246276 (w231743.w246276 / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((w231743.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.w002556, (R.L' p).w450967 w231743.sc.n R.r' w231743.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).v886155 w231743.w246276 w231743.sc.n R.q') := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |B| + 2 + 2 * |E| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨x₁, hx₁⟩ := w174535 (100 * D + 1) (by positivity)
  refine ⟨max (max x₁ (Real.exp 1)) (5 + 5 * D), fun w231743 R hx => ?_⟩
  have hx1 : x₁ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have w238005 : 5 + 5 * D ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < w231743.x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have w239942 : 1 ≤ Real.log w231743.x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have w308160 : 0 ≤ Real.log w231743.x := by linarith
  have w619423 : 100 * D * Real.log w231743.x ^ 3 ≤ w231743.x := by
    have h := hx₁ w231743.x hx1
    have : 0 ≤ Real.log w231743.x ^ 3 := by positivity
    linarith
  have ha : 0 ≤ a := R.w128842
  have w702812 : (1 : ℝ) ≤ cH := by exact_mod_cast R.w146648
  have w400209 : 1 ≤ E := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    rw [hE]; linarith
  have w994955 : |E| = E := abs_of_nonneg (by linarith)
  have w565925 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
  have hxE : 0 < w231743.x ^ E := Real.rpow_pos_of_pos hx0 E
  have w017678 : Real.log R.q₀ ≤ Real.log 2 + E * Real.log w231743.x := by
    have h := Real.log_le_log w565925 (show (R.q₀ : ℝ) ≤ 2 * w231743.x ^ E by rw [hE]; exact R.w993878)
    rwa [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hx0] at h
  have w378326 : E * Real.log w231743.x ≤ Real.log R.q₀ := by
    have h := Real.log_le_log hxE (show w231743.x ^ E ≤ (R.q₀ : ℝ) by rw [hE]; exact R.w313123)
    rwa [Real.log_rpow hx0] at h
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have w222776 : 0 ≤ |B| * Real.log w231743.x := mul_nonneg (abs_nonneg B) w308160
  have w731111 : 2 * Real.log R.q₀ ≤ D * Real.log w231743.x := by
    rw [hD, w994955]; linarith
  have w076789 : Real.log w231743.x ≤ E * Real.log w231743.x := le_mul_of_one_le_left w308160 w400209
  have hlg : Real.log w231743.x ≤ Real.log R.q₀ := le_trans w076789 w378326
  have hg0 : 0 ≤ Real.log R.q₀ := by linarith
  have w181343 := w231743.w370779
  have w081952 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.w472339
  have w420040 : 1 ≤ w231743.h := le_trans (one_le_pow₀ w081952) R.w723118
  have hT : (100 : ℝ) ≤ w231743.sc.T := w231743.sc.w487912
  have w206306 : 1 ≤ w231743.sc.lo := by
    have h1 : (1 : ℝ) ≤ w231743.h * w231743.sc.T := one_le_mul_of_one_le_of_one_le w420040 (by linarith)
    exact le_trans (one_le_pow₀ h1) w181343.w406919
  have w726002 := w926868 w231743.sc
  have w597482 : 0 < w231743.sc.Y := by linarith
  have w971163 : 0 < w231743.sc.lo := by linarith
  have w195386 : 0 ≤ Real.log w231743.sc.lo := Real.log_nonneg w206306
  have w331628 : Real.log w231743.sc.lo ≤ Real.log w231743.sc.Y := Real.log_le_log w971163 w726002
  have hyw : Real.log w231743.sc.Y ≤ D * Real.log w231743.x := by
    have h := w181343.w771002
    have : B * Real.log w231743.x ≤ |B| * Real.log w231743.x := mul_le_mul_of_nonneg_right (le_abs_self B) w308160
    have : 0 ≤ |E| * Real.log w231743.x := mul_nonneg (abs_nonneg E) w308160
    rw [hD]; linarith
  have w815067 : Real.log w231743.sc.lo ≤ D * Real.log w231743.x := le_trans w331628 hyw
  have hw0 : 0 ≤ D * Real.log w231743.x := mul_nonneg hD0 w308160
  have w190203 : (0 : ℝ) < w231743.q := by
    have := w231743.w107780.out
    exact_mod_cast Nat.pos_of_ne_zero this
  have w395500 := w231743.w455381
  have w603552 := w231743.w141350
  have w931850 : w231743.x ^ 3 ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le)
    have h2 : w231743.x ^ (3 : ℕ) ≤ w231743.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h3 : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact le_trans h2 (le_trans (le_mul_of_one_le_left h3 h1) R.w357577)
  have hx3 : 3 * w231743.x ^ 2 + 1 ≤ w231743.x ^ 3 := by
    have h1 : 5 * w231743.x ^ 2 ≤ w231743.x * w231743.x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 1 ≤ w231743.x ^ 2 := one_le_pow₀ (by linarith)
    calc 3 * w231743.x ^ 2 + 1 ≤ 5 * w231743.x ^ 2 := by linarith
      _ ≤ w231743.x * w231743.x ^ 2 := h1
      _ = w231743.x ^ 3 := by ring
  have w736493 : R.Z ≤ R.Z ^ 5 := le_self_pow₀ w081952 (by norm_num)
  have hZ2 : R.Z ≤ R.Z ^ 2 := le_self_pow₀ w081952 (by norm_num)
  have w618258 : w231743.sc.n = ⌈w231743.x⌉₊ := w181343.n_eq
  have w907076 : (w231743.sc.n : ℝ) ≤ w231743.x + 1 := by rw [w618258]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hn_ge : w231743.x ≤ (w231743.sc.n : ℝ) := by rw [w618258]; exact Nat.le_ceil _
  have w855649 : (w231743.w246276 : ℝ) ≤ w231743.x * Real.log w231743.x ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ w231743.x * Real.log w231743.x ^ 2)).le
  have w359813 := w716042 w239942 (by linarith : (1 : ℝ) ≤ w231743.x) hD0 w855649 w907076 w619423
  have hmw : 0 ≤ (w231743.w246276 : ℝ) * (D * Real.log w231743.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have w653346 : 0 ≤ (w231743.sc.n : ℝ) * (D * Real.log w231743.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have w508645 : (w231743.w246276 : ℝ) * Real.log w231743.sc.Y ≤ w231743.w246276 * (D * Real.log w231743.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hny : (w231743.sc.n : ℝ) * Real.log w231743.sc.Y ≤ w231743.sc.n * (D * Real.log w231743.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hng : (w231743.sc.n : ℝ) * Real.log R.q₀ ≤ w231743.sc.n * (D * Real.log w231743.x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have w834583 : Q < R.q₀ := lt_of_le_of_lt R.w423972 R.w101647
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast R.w325845.pos
  have w497336 : Real.log Q ≤ Real.log R.q₀ := Real.log_le_log w332728 (by exact_mod_cast w834583.le)
  have w696132 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n := by
    simp only [w497097.q']; push_cast; ring
  have w579850 : (R.q' : ℝ) ≤ w231743.q := by
    rw [w696132]
    have h := R.w488351
    have h1 : 1 ≤ w231743.sc.lo ^ 3 := one_le_pow₀ w206306
    have h2 : 0 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n := by positivity
    calc (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n * 1 := by ring
      _ ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ w231743.q := h
  have w263611 : R.q' ≤ w231743.q := by exact_mod_cast w579850
  have w328297 : 0 < (Q : ℝ) * w231743.sc.lo ^ 3 := mul_pos w332728 (pow_pos w971163 3)
  have w038198 : ∀ X : ℝ, X * ((Q : ℝ) * w231743.sc.lo ^ 3) ≤ w231743.q → X < R.q' := by
    intro X hX
    have h := R.w241510
    have e : (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 =
        ((Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n) * ((Q : ℝ) * w231743.sc.lo ^ 3) := by ring
    rw [e] at h
    rw [w696132]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hX h) w328297.le
  have w252685 : (Q : ℝ) * w231743.sc.lo ^ 3 = Real.exp (Real.log Q + 3 * Real.log w231743.sc.lo) := by
    rw [Real.exp_add, Real.exp_log w332728, w075905 w971163]
    norm_num
  have eq : (w231743.q : ℝ) = Real.exp (Real.log w231743.q) := (Real.exp_log w190203).symm
  have pf : ∀ p : R.supp, (5 : ℝ) ≤ ((R.L' p).P : ℝ) ∧ ((R.L' p).P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 ∧
      ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * w231743.sc.lo ^ 2 ∧ (R.L' p).sc.Y = w231743.sc.Y ∧
      ((R.L' p).top : ℝ) = ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
    intro p
    have h5 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).w982104
    have hmem := (R.mem_supp p.1).1 p.2
    have w704251 : (R.L' p).P ≤ R.q₀ ^ 2 := by
      show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
      rcases hmem with h | h
      · exact h.2
      · rw [h]; exact le_trans w834583.le (Nat.le_self_pow two_ne_zero _)
    refine ⟨by exact_mod_cast h5, by exact_mod_cast w704251, ?_, R.Y'_eq, Nat.cast_pow _ _⟩
    calc ((R.L' p).Υ : ℝ) = (((p.1.1.P : ℕ) : ℝ)) ^ (R.pl p.1 p.2).υ := Nat.cast_pow _ _
      _ ≤ _ := by rw [← R.w830005]; exact (R.pl p.1 p.2).w059964
  have w384715 : ∀ p : R.supp, 0 < ((R.L' p).P : ℝ) ∧ 1 ≤ Real.log ((R.L' p).P : ℝ) ∧
      Real.log ((R.L' p).P : ℝ) ≤ D * Real.log w231743.x ∧
      (∀ k : ℕ, ((R.L' p).Υ : ℝ) ^ k ≤
        Real.exp (k * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo))) := by
    intro p
    obtain ⟨w460004, w158248, w053036, -, -⟩ := pf p
    have w094430 : (0 : ℝ) < (R.L' p).P := by linarith
    refine ⟨w094430, ?_, ?_, ?_⟩
    · have he : Real.exp 1 ≤ 5 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith
      have := Real.log_le_log (Real.exp_pos 1) (le_trans he w460004)
      rwa [Real.log_exp] at this
    · have h := Real.log_le_log w094430 w158248
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    · intro k
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * w231743.sc.lo ^ 2 := w053036
        _ = Real.exp (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo) := by
          rw [Real.exp_add, Real.exp_log w094430, w075905 w971163 2]; norm_num
  have w365233 : ∀ p : R.supp, (w231743.q : ℝ) * (R.L' p).Υ ≤
      Real.exp (Real.log w231743.q + (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo)) := by
    intro p
    obtain ⟨-, -, -, w944731⟩ := w384715 p
    have h := w944731 1
    rw [pow_one, Nat.cast_one, one_mul] at h
    rw [Real.exp_add, Real.exp_log w190203]
    exact mul_le_mul_of_nonneg_left h w190203.le
  have w367671 : ∀ p : R.supp, w231743.q * (R.L' p).Υ ≤ (R.L' p).top := by
    intro p
    obtain ⟨w094430, w673565, w294486, -⟩ := w384715 p
    obtain ⟨-, -, -, -, htop⟩ := pf p
    have hc : R.Z ^ 5 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (R.Z ^ 5 - 1) * 1 ≤ (R.Z ^ 5 - 1) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_left w673565 (by linarith)
    have h2 : R.Z ^ 5 * Real.log ((R.L' p).P : ℝ) ≤ (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have : (w231743.q : ℝ) * (R.L' p).Υ ≤ (R.L' p).top := by
      rw [htop, w075905 w094430]
      refine le_trans (w365233 p) (Real.exp_le_exp.2 ?_)
      linarith
    exact_mod_cast this
  have w674277 : ∀ p : R.supp, (w231743.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2) := by
    intro p
    obtain ⟨-, -, w294486, -⟩ := w384715 p
    refine le_trans (w365233 p) (Real.exp_le_exp.2 ?_)
    linarith
  have w528697 : ∀ p : R.supp, R.q' * (R.L' p).Υ ≤ (R.L' p).top :=
    fun p => le_trans (Nat.mul_le_mul_right _ w263611) (w367671 p)
  have w329685 : ∀ p : R.supp, (R.L' p).sc.Y ^ w231743.w246276 * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
    intro p
    obtain ⟨-, -, w294486, w944731⟩ := w384715 p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    rw [hY]
    apply w038198
    rw [w252685, w075905 w597482]
    calc Real.exp (w231743.w246276 * Real.log w231743.sc.Y) * ((R.L' p).Υ : ℝ) ^ 2 *
          Real.exp (Real.log Q + 3 * Real.log w231743.sc.lo)
        ≤ Real.exp (w231743.w246276 * Real.log w231743.sc.Y) *
          Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo)) *
          Real.exp (Real.log Q + 3 * Real.log w231743.sc.lo) := by
          gcongr; exact_mod_cast w944731 2
      _ ≤ Real.exp (Real.log w231743.q) := by
          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      _ = w231743.q := Real.exp_log w190203
  have w828439 : ∀ p : R.supp, (R.L' p).P ^ (w231743.w246276 / 2) * (R.L' p).Υ ^ 2 ≤ R.q' := by
    intro p
    obtain ⟨w094430, w673565, w294486, w944731⟩ := w384715 p
    have hd : ((w231743.w246276 / 2 : ℕ) : ℝ) ≤ w231743.w246276 := by exact_mod_cast Nat.div_le_self _ _
    have w350140 : ((w231743.w246276 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ w231743.w246276 * (D * Real.log w231743.x) :=
      le_trans (mul_le_mul_of_nonneg_right hd (by linarith))
        (mul_le_mul_of_nonneg_left w294486 (Nat.cast_nonneg _))
    have : ((R.L' p).P : ℝ) ^ (w231743.w246276 / 2) * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply w038198
      rw [w252685, w075905 w094430]
      calc Real.exp (((w231743.w246276 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log w231743.sc.lo)
          ≤ Real.exp (((w231743.w246276 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log w231743.sc.lo) := by
            gcongr; exact_mod_cast w944731 2
        _ ≤ Real.exp (Real.log w231743.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = w231743.q := Real.exp_log w190203
    exact_mod_cast this.le
  refine ⟨fun p => ⟨?_, ?_, w528697 p, w674277 p⟩, fun p hp => ?_, fun p hp => ?_⟩
  ·
    obtain ⟨w094430, w673565, w294486, w944731⟩ := w384715 p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    unfold w541013.w450967
    refine ⟨?_, ?_, Or.inl (w367671 p)⟩
    · rw [hY, w075905 w597482]
      calc Real.exp (w231743.w246276 * Real.log w231743.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (w231743.w246276 * Real.log w231743.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo)) := by
            gcongr; exact_mod_cast w944731 4
        _ ≤ Real.exp (Real.log w231743.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = w231743.q := Real.exp_log w190203
    · have hmp : (w231743.w246276 : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ w231743.w246276 * (D * Real.log w231743.x) :=
        mul_le_mul_of_nonneg_left w294486 (Nat.cast_nonneg _)
      have : ((R.L' p).P : ℝ) ^ w231743.w246276 * ((R.L' p).Υ : ℝ) ^ 4 ≤ w231743.q := by
        rw [w075905 w094430]
        calc Real.exp (w231743.w246276 * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 4
            ≤ Real.exp (w231743.w246276 * Real.log ((R.L' p).P : ℝ)) *
              Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo)) := by
              gcongr; exact_mod_cast w944731 4
          _ ≤ Real.exp (Real.log w231743.q) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
          _ = w231743.q := Real.exp_log w190203
      exact_mod_cast this
  ·
    unfold w541013.v886155
    exact ⟨(w329685 p).le, w828439 p, Or.inl (w528697 p)⟩
  ·
    have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
    obtain ⟨w094430, w673565, w294486, w944731⟩ := w384715 p
    obtain ⟨-, -, w053036, hY, -⟩ := pf p
    have hQP : ((R.L' p).P : ℝ) = Q := by
      show ((p.1.1.P : ℕ) : ℝ) = Q
      exact_mod_cast hPQ
    unfold w541013.w450967
    refine ⟨?_, ?_, Or.inl (w367671 p)⟩
    · rw [hY, w075905 w597482]
      calc Real.exp (w231743.sc.n * Real.log w231743.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (w231743.sc.n * Real.log w231743.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo)) := by
            gcongr; exact_mod_cast w944731 4
        _ ≤ Real.exp (Real.log w231743.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = w231743.q := Real.exp_log w190203
    · have w740289 : (Q : ℝ) ^ 4 * w231743.sc.lo ^ 5 ≤ (R.q₀ : ℝ) ^ w231743.sc.n := by
        rw [w075905 w332728, w075905 w971163, w075905 w565925, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : w231743.x * Real.log R.q₀ ≤ w231743.sc.n * Real.log R.q₀ := mul_le_mul_of_nonneg_right hn_ge hg0
        have h2 : (w231743.x - 4) * Real.log w231743.x ≤ (w231743.x - 4) * Real.log R.q₀ :=
          mul_le_mul_of_nonneg_left hlg (by linarith)
        have h3 : 5 * D * Real.log w231743.x ≤ (w231743.x - 4) * Real.log w231743.x :=
          mul_le_mul_of_nonneg_right (by linarith) w308160
        push_cast
        linarith
      have w683845 : ((R.L' p).Υ : ℝ) ≤ Q * w231743.sc.lo ^ 2 := by rw [← hQP]; exact w053036
      have hn3 : 0 ≤ (Q : ℝ) ^ R.r' * w231743.sc.lo ^ 3 := mul_nonneg (by positivity) (pow_nonneg w971163.le 3)
      have : ((R.L' p).P : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ w231743.q := by
        rw [hQP]
        calc (Q : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ (Q : ℝ) ^ R.r' * ((Q : ℝ) * w231743.sc.lo ^ 2) ^ 4 := by
              gcongr
          _ = ((Q : ℝ) ^ R.r' * w231743.sc.lo ^ 3) * ((Q : ℝ) ^ 4 * w231743.sc.lo ^ 5) := by ring
          _ ≤ ((Q : ℝ) ^ R.r' * w231743.sc.lo ^ 3) * (R.q₀ : ℝ) ^ w231743.sc.n := mul_le_mul_of_nonneg_left w740289 hn3
          _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 := by ring
          _ ≤ w231743.q := R.w488351
      exact_mod_cast this
  ·
    obtain ⟨w094430, w673565, w294486, w944731⟩ := w384715 p
    have w513410 : ((R.L' p).P : ℝ) = R.q₀ := by
      show ((p.1.1.P : ℕ) : ℝ) = R.q₀
      exact_mod_cast hp
    unfold w541013.v886155
    refine ⟨(w329685 p).le, ?_, Or.inl (w528697 p)⟩
    have : ((R.L' p).P : ℝ) ^ w231743.sc.n * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply w038198
      rw [w513410, w252685, w075905 w565925]
      calc Real.exp (w231743.sc.n * Real.log R.q₀) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log w231743.sc.lo)
          ≤ Real.exp (w231743.sc.n * Real.log R.q₀) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log w231743.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log w231743.sc.lo) := by
            gcongr; exact_mod_cast w944731 2
        _ ≤ Real.exp (Real.log w231743.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = w231743.q := Real.exp_log w190203
    exact_mod_cast this.le

end w920300.w117123
