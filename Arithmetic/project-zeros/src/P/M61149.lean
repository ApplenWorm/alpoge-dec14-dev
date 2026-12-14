module

public import P.M17872
public import P.M58629
public import P.M60211

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w883580 w357961 w357961.w080701 w903466
open w203252

theorem w737343 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {sc : w816080}
    {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t)
    (hη : η ≤ 1 / 100) :
    3 / 4 * Real.sqrt (v307400.w249205 sc.n (w858600 h η (w716736 A f))) ≤
        Real.sqrt (v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f))) ∧
      Real.sqrt (v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f))) ≤
        Real.sqrt (v307400.w249205 sc.n (w858600 h η (w716736 A f))) ∧
      v307400.w249205 sc.n (w858600 h η (w716736 A f)) ≤ m * Fintype.card σ ∧
      lam * (v307400.w249205 sc.n (w858600 h η (w716736 A f)) - v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f))) / 2 ≤
        A * h * (∑ π, ((w189047.w225257 (f (e.up π))).wt η m k₀ k₁ - (w189047.w225257 (f (e.lo π))).wt η m k₀ k₁)) +
          2 * h * η * Fintype.card σ := by
  classical
  clear hη
  have hh : 0 < h := lt_of_lt_of_le (NNReal.coe_pos.2 hH.w162176) hH.w318159
  have w458178 : 0 < η := hH.w890138
  have w605702 : 0 < lam := by linarith [hH.w571296]
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.w904357
  have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.w349825
  have w532320 : (0 : ℝ) ≤ k₀ := by exact_mod_cast hH.w274595
  have hr : Real.exp (k₁ * η) ≤ 19 / 10 := by
    have h1 := hH.ratio
    have w164070 : (1.9 : ℝ) = 19 / 10 := by norm_num
    rw [w164070] at h1
    exact h1
  have w578897 : (k₁ : ℝ) * η ≤ 9 / 10 := by linarith [Real.add_one_le_exp ((k₁ : ℝ) * η)]
  set S := Finset.Ico k₀ k₁ with w677583
  have hcard : (S.card : ℝ) * η ≤ 9 / 10 := by
    rw [w677583, Int.card_Ico]
    rcases le_or_gt k₀ k₁ with hle | hlt
    · have h1 : (((k₁ - k₀).toNat : ℤ) : ℝ) = (k₁ : ℝ) - k₀ := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have h2 : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by exact_mod_cast h1
      rw [h2, sub_mul]; linarith [mul_nonneg w532320 w458178.le]
    · rw [Int.toNat_eq_zero.2 (by omega)]; norm_num
  have w400209 : ∀ k ∈ S, Real.exp ((k + 1) * η) ≤ 19 / 10 := by
    intro k hk
    rw [w677583] at hk
    have hk' := Finset.mem_Ico.1 hk
    have h1 : (k : ℝ) + 1 ≤ k₁ := by exact_mod_cast (show k + 1 ≤ k₁ by omega)
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 w458178.le)).trans hr
  have w520599 : ∀ k : ℤ, (w561867.v054334 h η lam k : ℝ) = h * Real.exp ((k + 1) * η) / lam := fun k =>
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) w605702.le)
  have w018247 : ∀ k : ℤ, (0 : ℝ) ≤ w561867.v054334 h η lam k := fun k => (w561867.v054334 h η lam k).2
  have w192227 : ∀ k ∈ S, (w561867.v054334 h η lam k : ℝ) ≤ 1 / 8 := by
    intro k hk
    rw [w520599, div_le_iff₀ w605702]
    linarith [mul_le_mul_of_nonneg_left (w400209 k hk) hh.le, hH.w571296]
  have hlφ : ∀ k : ℤ, lam * (w561867.v054334 h η lam k : ℝ) = h * Real.exp ((k + 1) * η) := by
    intro k; rw [w520599]; field_simp
  have w729648 : ∀ α j k, (w716736 A f α j k : ℝ) = A * (if j < f α k then 1 else 0) := by
    intro α j k
    simp only [w716736, w773381, w189047.w225257]
    split_ifs <;> simp
  have w868476 : ∀ α j k, k ∉ S → w716736 A f α j k = 0 := by
    intro α j k hk
    by_contra w713276
    exact hk (Finset.mem_Ico.2 ((hH.ok α).2.2.2 j k w713276))
  have w349644 : ∀ π k, f (e.lo π) k < f (e.up π) k → k ∈ S := by
    intro π k hlt
    by_contra hk
    have h0 := w868476 (e.up π) (f (e.lo π) k) k hk
    have h1 : (w716736 A f (e.up π) (f (e.lo π) k) k : ℝ) = A := by
      rw [w729648, if_pos hlt, mul_one]
    rw [h0, NNReal.coe_zero] at h1
    linarith
  have w695223 : ∀ α j k, k ∉ S → w352927 e h η lam A f α j k = 0 := by
    intro α j k hk
    by_cases hα : ∃ p, e (Sum.inl p) = α
    · obtain ⟨⟨π, i⟩, rfl⟩ := hα
      have hc : ¬ (j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k) := fun hc => hk (w349644 π k hc.2)
      fin_cases i
      · show w352927 e h η lam A f (e.up π) j k = 0
        rw [w347428 e h η lam A f π j k, if_neg hc]
        exact w868476 _ j k hk
      · show w352927 e h η lam A f (e.lo π) j k = 0
        rw [w127112 e h η lam A f π j k, if_neg hc]
        exact w868476 _ j k hk
    · push_neg at hα
      rw [w691062 e h η lam A f α hα]
      exact w868476 α j k hk
  have hP : v307400.w249205 sc.n (w858600 h η (w716736 A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w716736 A f α j k : ℝ) ^ 2 := by
    unfold v307400.w249205 w858600
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => w267555 hh w458178 sc.n (w716736 A f α) S (w868476 α)
  have hP' : v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w352927 e h η lam A f α j k : ℝ) ^ 2 := by
    unfold v307400.w249205 w858600
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ =>
      w267555 hh w458178 sc.n (w352927 e h η lam A f α) S (w695223 α)
  have w220495 : ∀ π k j,
      ((w716736 A f (e.up π) j k : ℝ) ^ 2 - (w352927 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        ((w716736 A f (e.lo π) j k : ℝ) ^ 2 - (w352927 e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (w561867.v054334 h η lam k : ℝ) - 2 * (w561867.v054334 h η lam k : ℝ) ^ 2 else 0 := by
    intro π k j
    rw [w347428 e h η lam A f π j k, w127112 e h η lam A f π j k]
    by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
    · rw [if_pos hc, if_pos hc, if_pos hc]
      obtain ⟨hc1, w009678⟩ := hc
      have hu : (w716736 A f (e.up π) j k : ℝ) = A := by
        rw [w729648, if_pos (by omega), mul_one]
      have hl : (w716736 A f (e.lo π) j k : ℝ) = 0 := by
        rw [w729648, if_neg (by omega), mul_zero]
      have hφA : w561867.v054334 h η lam k ≤ w716736 A f (e.up π) j k := by
        rw [← NNReal.coe_le_coe, hu]; linarith [w192227 k (w349644 π k w009678)]
      rw [NNReal.coe_sub hφA, NNReal.coe_add, hu, hl]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      ring
  have w270284 : ∀ π k, ∑ j ∈ Finset.range sc.n, (if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (w561867.v054334 h η lam k : ℝ) - 2 * (w561867.v054334 h η lam k : ℝ) ^ 2 else 0) =
      if f (e.lo π) k < f (e.up π) k then
        2 * A * (w561867.v054334 h η lam k : ℝ) - 2 * (w561867.v054334 h η lam k : ℝ) ^ 2 else 0 := by
    intro π k
    by_cases hg : f (e.lo π) k < f (e.up π) k
    · rw [if_pos hg]
      simp only [hg, and_true]
      rw [Finset.sum_ite_eq' (Finset.range sc.n) (f (e.lo π) k), if_pos]
      rw [Finset.mem_range]
      have := hH.w079639 (e.up π) k
      have := hH.w206267
      omega
    · rw [if_neg hg]
      exact Finset.sum_eq_zero fun j _ => if_neg fun hc => hg hc.2
  have hpi : ∀ π,
      (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w716736 A f (e.up π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w352927 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w716736 A f (e.lo π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w352927 e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (w561867.v054334 h η lam k : ℝ) - 2 * (w561867.v054334 h η lam k : ℝ) ^ 2 else 0) := by
    intro π
    calc _ = ∑ j ∈ Finset.range sc.n, ∑ k ∈ S,
            (((w716736 A f (e.up π) j k : ℝ) ^ 2 - (w352927 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((w716736 A f (e.lo π) j k : ℝ) ^ 2 - (w352927 e h η lam A f (e.lo π) j k : ℝ) ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ k ∈ S, ∑ j ∈ Finset.range sc.n,
            (((w716736 A f (e.up π) j k : ℝ) ^ 2 - (w352927 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((w716736 A f (e.lo π) j k : ℝ) ^ 2 - (w352927 e h η lam A f (e.lo π) j k : ℝ) ^ 2)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_congr rfl fun j _ => w220495 π k j, w270284 π k]
  have hinj : Function.Injective (fun π : Pl => e.up π) := fun a b hab =>
    congrArg Prod.fst (Sum.inl_injective (e.injective hab))
  have hsplit : ∀ Z : σ → ℝ, (∀ α, (∀ p, e (Sum.inl p) ≠ α) → Z α = 0) →
      ∑ α, Z α = ∑ π, (Z (e.up π) + Z (e.lo π)) := by
    intro Z w512847
    have hι : Function.Injective (fun p : Pl × Fin 2 => e (Sum.inl p)) :=
      e.injective.comp Sum.inl_injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Pl × Fin 2 => e (Sum.inl p))) ?_]
    · rw [Finset.sum_image (by intro x _ y _ hxy; exact hι hxy), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun π _ => Fin.sum_univ_two _
    · intro α _ hα
      apply w512847
      intro p hp
      exact hα (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
  have w760850 : ∀ Z : σ → ℝ, (∀ α, 0 ≤ Z α) → ∑ π, Z (e.up π) ≤ ∑ α, Z α := by
    intro Z w512847
    calc ∑ π, Z (e.up π) = ∑ α ∈ Finset.univ.image (fun π : Pl => e.up π), Z α :=
          (Finset.sum_image (by intro x _ y _ hxy; exact hinj hxy)).symm
      _ ≤ ∑ α, Z α := Finset.sum_le_univ_sum_of_nonneg w512847
  have hXY : (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w716736 A f α j k : ℝ) ^ 2) -
      (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w352927 e h η lam A f α j k : ℝ) ^ 2) =
      ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (w561867.v054334 h η lam k : ℝ) - 2 * (w561867.v054334 h η lam k : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib, hsplit _ ?_]
    · exact Finset.sum_congr rfl fun π _ => hpi π
    · intro α hα
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [w691062 e h η lam A f α hα j k]
  set Q := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w716736 A f α j k : ℝ) ^ 2 with w880091
  set Q' := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w352927 e h η lam A f α j k : ℝ) ^ 2 with w233936
  set w413139 := ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (w561867.v054334 h η lam k : ℝ) - 2 * (w561867.v054334 h η lam k : ℝ) ^ 2 else 0) with w903792
  have w307765 : 0 ≤ Q := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have w241985 : 0 ≤ w413139 := Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun k hk => by
    split_ifs
    · exact w942303 (w018247 k) (by linarith [w192227 k hk])
    · exact le_refl 0
  have w965036 : ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) ≤ Q := by
    refine le_trans (Finset.sum_le_sum fun π _ => ?_)
      (w760850 (fun α => ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w716736 A f α j k : ℝ) ^ 2)
        fun α => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    beta_reduce
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hg
    · have hmem : f (e.lo π) k ∈ Finset.range sc.n := by
        rw [Finset.mem_range]
        have := hH.w079639 (e.up π) k
        have := hH.w206267
        omega
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => sq_nonneg _) hmem)
      show (A : ℝ) ^ 2 = (w716736 A f (e.up π) (f (e.lo π) k) k : ℝ) ^ 2
      rw [w729648, if_pos hg, mul_one]
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have w299479 : w413139 ≤ 7 / 16 * Q := by
    calc w413139 ≤ ∑ π, ∑ k ∈ S, 7 / 16 * (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k hk => by
            split_ifs
            · exact w688582 hA2 (w018247 k) (w192227 k hk)
            · norm_num
      _ = 7 / 16 * ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ 7 / 16 * Q := mul_le_mul_of_nonneg_left w965036 (by norm_num)
  have w948457 : ∀ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (w716736 A f α j k : ℝ) ^ 2 ≤ S.card * m := by
    intro α
    rw [Finset.sum_comm]
    calc ∑ k ∈ S, ∑ j ∈ Finset.range sc.n, (w716736 A f α j k : ℝ) ^ 2
        ≤ ∑ k ∈ S, (m : ℝ) := Finset.sum_le_sum fun k _ => by
          calc ∑ j ∈ Finset.range sc.n, (w716736 A f α j k : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.range sc.n, (if j < f α k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  rw [w729648]
                  split_ifs
                  · rw [mul_one]; exact pow_le_one₀ (NNReal.coe_nonneg A) hA1
                  · norm_num
            _ ≤ m := w016050 (hH.w079639 α k)
      _ = S.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have w884515 : Q ≤ Fintype.card σ * (S.card * m) := by
    calc Q ≤ ∑ _α : σ, ((S.card : ℝ) * m) := Finset.sum_le_sum fun α _ => w948457 α
      _ = Fintype.card σ * (S.card * m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ π, (w189047.w225257 (f (e.up π))).wt η m k₀ k₁ - (w189047.w225257 (f (e.lo π))).wt η m k₀ k₁ =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) := by
    intro π
    rw [w956584 _ (hH.w079639 (e.up π)), w956584 _ (hH.w079639 (e.lo π)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hH.w284285 π k
    split_ifs with hg
    · have h1 : f (e.up π) k = f (e.lo π) k + 1 := by omega
      rw [h1]; push_cast; ring
    · have h1 : f (e.up π) k = f (e.lo π) k := by omega
      rw [h1]; ring
  have hiv : ∀ π, ∀ k ∈ S, lam * η * (if f (e.lo π) k < f (e.up π) k then
        2 * A * (w561867.v054334 h η lam k : ℝ) - 2 * (w561867.v054334 h η lam k : ℝ) ^ 2 else 0) / 2 ≤
      A * h * (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) +
        h * η * (19 / 10 * η) := by
    intro π k hk
    split_ifs with hg
    · have w265388 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
        rw [← Real.exp_add]; congr 1; ring
      have w194475 : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
        rw [← Real.exp_add]; congr 1; ring
      exact w861192 w458178 hh (NNReal.coe_nonneg A) hA1 (w018247 k) (hlφ k) (w400209 k hk) (Real.exp_pos _) w265388 w194475
    · have hpos := mul_pos (mul_pos hh w458178) (mul_pos (by norm_num : (0 : ℝ) < 19 / 10) w458178)
      simp only [mul_zero, zero_div, zero_add]
      exact hpos.le
  have hsum : lam * η * w413139 / 2 ≤ ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) := by
    rw [w903792, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hiv π k hk
  have w596486 : ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) =
      A * h * ∑ π, ((w189047.w225257 (f (e.up π))).wt η m k₀ k₁ - (w189047.w225257 (f (e.lo π))).wt η m k₀ k₁) +
        Fintype.card Pl * (S.card * (h * η * (19 / 10 * η))) := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have w435952 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  have w356085 : 0 ≤ h * η := (mul_pos hh w458178).le
  have w009678 := w909485 w356085 hcard (Nat.cast_nonneg (Fintype.card Pl)) w435952
  have w038899 : 9 / 16 * Q ≤ Q' := by linarith
  rw [hP, hP']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w799019 w458178.le w038899
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) w458178.le)
  · exact w067870 w458178.le w884515 hcard (Nat.cast_nonneg m) (Nat.cast_nonneg _)
  · have hL : lam * (η * Q - η * Q') / 2 = lam * η * w413139 / 2 := by rw [← hXY]; ring
    rw [hL]
    linarith [hsum, w596486, w009678]

end w920300.w502244.w767491
