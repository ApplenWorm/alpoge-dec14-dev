import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

theorem w916147 (e t : ℕ → ℂ) (n : ℕ) (B Q μ : ℝ) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (he0 : e 0 = 1)
    (he : ∀ j : ℕ, (j : ℂ) * e j = -∑ i ∈ Finset.range j, e i * t (j - i))
    (ht : ∀ i, 1 ≤ i → i ≤ n → ‖t i‖ ≤ B * Q ^ i * μ) :
    ∀ j, 1 ≤ j → j ≤ n → ‖e j‖ ≤ ((1 + B) * Q) ^ j * μ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj1 hjn
  have w417284 : 1 ≤ 1 + B := by linarith
  have w202065 : 0 ≤ (1 + B) * Q := mul_nonneg (by linarith) hQ
  have w740289 : ∀ i < j, ‖e i‖ ≤ ((1 + B) * Q) ^ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [he0]
    · calc ‖e i‖ ≤ ((1 + B) * Q) ^ i * μ := ih i hi hpos (by omega)
        _ ≤ ((1 + B) * Q) ^ i * 1 := mul_le_mul_of_nonneg_left hμ1 (pow_nonneg w202065 i)
        _ = _ := mul_one _
  have w220495 : ∀ i ∈ Finset.range j, ‖e i * t (j - i)‖ ≤ ((1 + B) * Q) ^ j * μ := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul]
    have h1 := w740289 i hi
    have h2 := ht (j - i) (by omega) (by omega)
    have w462571 : (1 + B) ^ i * B ≤ (1 + B) ^ j := by
      calc (1 + B) ^ i * B ≤ (1 + B) ^ i * (1 + B) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) i)
        _ = (1 + B) ^ (i + 1) := (pow_succ _ _).symm
        _ ≤ (1 + B) ^ j := pow_le_pow_right₀ w417284 (by omega)
    have w871645 : Q ^ i * Q ^ (j - i) = Q ^ j := by rw [← pow_add]; congr 1; omega
    have w868916 : 0 ≤ Q ^ j := pow_nonneg hQ j
    calc ‖e i‖ * ‖t (j - i)‖ ≤ ((1 + B) * Q) ^ i * (B * Q ^ (j - i) * μ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg w202065 i)
      _ = ((1 + B) ^ i * B) * (Q ^ i * Q ^ (j - i)) * μ := by rw [mul_pow]; ring
      _ ≤ (1 + B) ^ j * Q ^ j * μ := by
          rw [w871645]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w462571 w868916) hμ0
      _ = ((1 + B) * Q) ^ j * μ := by rw [mul_pow]
  have hsum : ‖∑ i ∈ Finset.range j, e i * t (j - i)‖ ≤ j * (((1 + B) * Q) ^ j * μ) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ‖e i * t (j - i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range j, ((1 + B) * Q) ^ j * μ := Finset.sum_le_sum w220495
      _ = j * (((1 + B) * Q) ^ j * μ) := by simp
  have hj : (0 : ℝ) < j := by exact_mod_cast hj1
  have key : (j : ℝ) * ‖e j‖ ≤ j * (((1 + B) * Q) ^ j * μ) := by
    have h := congrArg norm (he j)
    rw [norm_mul, norm_neg, Complex.norm_natCast] at h
    rw [h]; exact hsum
  exact le_of_mul_le_mul_left key hj

theorem w803564 (z : ℂ) (d : ℕ) (hd : 1 ≤ d) (c : ℕ → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hc : ∀ j, 1 ≤ j → j ≤ d → ‖c j‖ ≤ b ^ j)
    (hz : z ^ d = ∑ j ∈ Finset.range d, c (j + 1) * z ^ (d - (j + 1))) : ‖z‖ ≤ d * b := by
  by_contra hlt
  rw [not_le] at hlt
  have w372449 : (0 : ℝ) < d := by exact_mod_cast hd
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hlt
  have hbz : b < ‖z‖ / d := by rw [lt_div_iff₀ w372449]; linarith [mul_comm (d : ℝ) b]
  have w220495 : ∀ j ∈ Finset.range d, ‖c (j + 1) * z ^ (d - (j + 1))‖ < ‖z‖ ^ d / d := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [norm_mul, norm_pow]
    have h1 : ‖c (j + 1)‖ ≤ b ^ (j + 1) := hc (j + 1) (by omega) (by omega)
    have h2 : b ^ (j + 1) < (‖z‖ / d) ^ (j + 1) := pow_lt_pow_left₀ hbz hb (by omega)
    have h3 : (‖z‖ / d) ^ (j + 1) ≤ ‖z‖ ^ (j + 1) / d := by
      rw [div_pow]
      apply div_le_div_of_nonneg_left (by positivity) w372449
      calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (d : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by exact_mod_cast hd) (by omega)
    have w775185 : ‖z‖ ^ (j + 1) * ‖z‖ ^ (d - (j + 1)) = ‖z‖ ^ d := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < ‖z‖ ^ (d - (j + 1)) := by positivity
    calc ‖c (j + 1)‖ * ‖z‖ ^ (d - (j + 1))
        < ‖z‖ ^ (j + 1) / d * ‖z‖ ^ (d - (j + 1)) := by
          apply mul_lt_mul_of_pos_right _ hpos
          linarith
      _ = ‖z‖ ^ d / d := by rw [div_mul_eq_mul_div, w775185]
  have w713276 : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have w501449 : ‖z‖ ^ d < ‖z‖ ^ d := by
    calc ‖z‖ ^ d = ‖∑ j ∈ Finset.range d, c (j + 1) * z ^ (d - (j + 1))‖ := by
          rw [← norm_pow, hz]
      _ ≤ ∑ j ∈ Finset.range d, ‖c (j + 1) * z ^ (d - (j + 1))‖ := norm_sum_le _ _
      _ < ∑ j ∈ Finset.range d, ‖z‖ ^ d / d := Finset.sum_lt_sum_of_nonempty w713276 w220495
      _ = ‖z‖ ^ d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  exact lt_irrefl _ w501449

theorem w231205 (σ : w687479 →+* ℂ) (p : w687479[X]) (c : w687479) (ρ : ℝ) :
    w290733 (fun z : ℂ => ‖z‖) (p.map σ) (σ c) ρ = w290733 (fun a => ‖σ a‖) p c ρ := by
  unfold w290733
  congr 1; funext j
  rw [← map_taylor, coeff_map]

theorem w026137 {K : Type} [Field K] [Algebra w687479 K] (χ : K →+* ℂ) (x : K)
    (p : w687479[X]) : χ (aeval x p) = (p.map (χ.comp (algebraMap w687479 K))).eval (χ x) := by
  rw [aeval_def, hom_eval₂, eval_map]

theorem w432477 : w216596 := by
  intro hL hT hV hB N₀ N w
  obtain ⟨A₁, hA₁⟩ := hT N₀ N w
  refine ⟨N₀ * (1 + (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁|), ?_⟩
  intro K _ _ _ F s b w816854 w795580 hN hw χ r R φ hφ w462405 w626069
  set B₁ : ℝ := (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁| with hB₁
  have w851138 : 0 ≤ B₁ := by positivity
  set σ : w687479 →+* ℂ := χ.comp (algebraMap w687479 K) with hσ
  let vA : AbsoluteValue w687479 ℝ :=
    { toFun := fun a => ‖χ (algebraMap w687479 K a)‖
      map_mul' := by intro a c; simp only [map_mul, norm_mul]
      nonneg' := fun a => norm_nonneg _
      eq_zero' := by intro a; simp
      add_le' := by intro a c; simp only [map_add]; exact norm_add_le _ _ }
  have w057364 : ∀ a, vA a = ‖σ a‖ := fun a => rfl
  have w083233 : ∀ j : ℕ, vA j = j := by
    intro j; rw [w057364, map_natCast, Complex.norm_natCast]
  obtain ⟨w208364, hfin, w372449, -, -⟩ := hL.w308158 w687479 K F s b w816854
  have w344415 := w816854.two
  have w351038 := hA₁ K F s b w816854 w795580 hN hw vA φ hφ w462405
  set T : ℂ := χ F.x with hT
  have w789912 : ∀ l, T - σ (b l) ≠ 0 := by
    intro l h
    have h' : χ (F.x - algebraMap w687479 K (b l)) = 0 := by rw [map_sub]; exact h
    rw [map_eq_zero] at h'
    apply w208364
    rw [sub_eq_zero.mp h']
    exact isAlgebraic_algebraMap (b l)
  obtain ⟨i₀, -, w159613⟩ := Finset.exists_min_image Finset.univ (fun l => ‖T - σ (b l)‖)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, fun ρ hρ => ?_⟩
  have w694965 : ρ = ‖T - σ (b i₀)‖ := by rw [hρ, map_sub]; rfl
  have w401770 : 0 < ρ := by rw [w694965]; exact norm_pos_iff.mpr (w789912 i₀)
  refine ⟨w401770, ?_⟩
  have w146422 : w355524 (fun z : ℂ => ‖z‖) (fun l => σ (b l)) r R := by
    refine ⟨w626069.1, fun i j hij => ?_⟩
    have h := w626069.2 i j hij
    simp only [← map_sub σ]
    exact h
  have hR : 0 < R := by
    have h := w626069.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    linarith [w626069.1, h.1, h.2]
  set μ : ℝ := min 1 (min (ρ / r) (R / ρ)) with hμ
  have hμ0 : 0 ≤ μ := by
    have := w626069.1
    exact le_min zero_le_one (le_min (by positivity) (by positivity))
  have hμ1 : μ ≤ 1 := min_le_left _ _
  set P : ℝ := ∏ l ∈ Finset.univ.erase i₀, ‖T - σ (b l)‖ with hP
  have hP0 : 0 < P := Finset.prod_pos fun l _ => norm_pos_iff.mpr (w789912 l)
  set ψ : K := φ * v809484 F b ^ w with hψ
  set L := IntermediateField.adjoin w687479 {F.x} with w842274
  have : CharZero w687479 := inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap w687479 L).injective
  have : FiniteDimensional L K := hfin
  set w981708 : L →+* ℂ := χ.comp (algebraMap L K) with w238886
  have htv : ∀ i, 1 ≤ i → i ≤ N₀ →
      ‖w981708 (Algebra.trace L K (ψ ^ i))‖ ≤ B₁ * (P ^ w) ^ i * μ := by
    intro i hi1 w999028
    obtain ⟨w558393, w964920⟩ := hL.w110439 w687479 K F s b w816854 w φ hφ i
    set p := v159054 F (ψ ^ i) with hp
    have w107972 : w981708 (Algebra.trace L K (ψ ^ i)) = (p.map σ).eval T := by
      rw [← w558393]
      show χ (algebraMap L K (aeval (IntermediateField.AdjoinSimple.gen w687479 F.x) p)) = _
      rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
        w026137]
    have w833363 := ((w351038 i hi1 w999028).2 w083233)
    have w357295 : v405338 (fun z : ℂ => ‖z‖) (fun l => σ (b l)) (p.map σ) (w * i) 1 A₁ := by
      intro i' j hj
      have h := w833363 i' j hj
      simp only [w057364] at h
      simp only [← map_sub σ]
      rw [w231205]
      exact h
    have w307406 : (p.map σ).eval (σ (b i₀)) = 0 := by
      rw [eval_map, eval₂_at_apply, hV K F s b w816854 w i hw hi1 φ hφ i₀, map_zero]
    have w138754 : (p.map σ).natDegree ≤ (s - 2) * (w * i) := by
      rw [← mul_assoc]; exact (natDegree_map_le).trans w964920
    have w921398 := hB s (w * i) (fun l => σ (b l)) (p.map σ) A₁ r R T i₀ w344415
      (Nat.mul_pos hw hi1) w146422 w138754 w307406 w357295 (fun l => w159613 l (Finset.mem_univ _))
    rw [w107972]
    have w221939 : s * (w * i) ≤ N₀ * (w * N₀) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ w999028)
    have hc : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * A₁ ≤ B₁ := by
      have h1 : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) ≤ (N₀ * (w * N₀) + 1 : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr w221939
        push_cast at h ⊢
        linarith
      have h2 : (2 : ℝ) ^ (s * (w * i)) ≤ 2 ^ (N₀ * (w * N₀)) :=
        pow_le_pow_right₀ (by norm_num) w221939
      calc _ ≤ ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * |A₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ B₁ := by
            rw [hB₁]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← w694965] at w921398
    refine le_trans w921398 ?_
    rw [← pow_mul]
    apply mul_le_mul_of_nonneg_right _ hμ0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hc
  obtain ⟨e, he0, hrec, w432456⟩ := hL.w053241 L K ψ
  set d := Module.finrank L K with hd
  have w490760 : d ≤ N₀ := by
    have : v957260 F = d := rfl
    omega
  have w110546 : 1 ≤ d := w372449
  have w491970 : ∀ j : ℕ, (j : ℂ) * χ (algebraMap L K (e j)) =
      -∑ i ∈ Finset.range j, χ (algebraMap L K (e i)) *
        χ (algebraMap L K (Algebra.trace L K (ψ ^ (j - i)))) := by
    intro j
    have h := congrArg χ (congrArg (algebraMap L K) (hrec j))
    simp only [map_mul, map_natCast, map_neg, map_sum] at h
    exact h
  have w819286 : χ (algebraMap L K (e 0)) = 1 := by rw [he0, map_one, map_one]
  have w162088 := w916147 (fun j => χ (algebraMap L K (e j)))
    (fun i => χ (algebraMap L K (Algebra.trace L K (ψ ^ i)))) d B₁ (P ^ w) μ w851138
    (pow_nonneg hP0.le w) hμ0 hμ1 w819286 w491970 (fun i h1 h2 => htv i h1 (h2.trans w490760))
  set u : ℝ := μ ^ ((d : ℝ)⁻¹) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hμ0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  have hud : u ^ d = μ := Real.rpow_inv_natCast_pow hμ0 (by omega)
  have hz : χ ψ ^ d = ∑ j ∈ Finset.range d,
      (-χ (algebraMap L K (e (j + 1)))) * χ ψ ^ (d - (j + 1)) := by
    have h := congrArg χ w432456
    rw [map_sum, map_zero, Finset.sum_range_succ'] at h
    simp only [Algebra.smul_def, map_mul, map_pow] at h
    rw [he0, map_one, map_one, one_mul, Nat.sub_zero] at h
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h
  have w202065 : 0 ≤ (1 + B₁) * P ^ w := mul_nonneg (by linarith) (pow_nonneg hP0.le w)
  have hzb := w803564 (χ ψ) d w110546 (fun j => -χ (algebraMap L K (e j)))
    ((1 + B₁) * P ^ w * u) (mul_nonneg w202065 hu0) (by
      intro j h1 h2
      show ‖-χ (algebraMap L K (e j))‖ ≤ _
      rw [norm_neg]
      calc ‖χ (algebraMap L K (e j))‖ ≤ ((1 + B₁) * P ^ w) ^ j * μ := w162088 j h1 h2
        _ ≤ ((1 + B₁) * P ^ w) ^ j * u ^ j := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg w202065 j)
            rw [← hud]
            exact pow_le_pow_of_le_one hu0 hu1 h2
        _ = _ := (mul_pow _ _ _).symm) hz
  have w450383 : χ (v809484 F b) = ∏ l, (T - σ (b l)) := by
    unfold v809484
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => map_sub χ _ _
  have hnz : ‖χ ψ‖ = ‖χ φ‖ * ρ ^ w * P ^ w := by
    rw [hψ, map_mul, map_pow, norm_mul, norm_pow, w450383, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← w694965, mul_pow, mul_assoc]
  have w106157 : 0 < P ^ w := pow_pos hP0 w
  have h1 : ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := by
    rw [hnz] at hzb
    have e' : (d : ℝ) * ((1 + B₁) * P ^ w * u) = (d * (1 + B₁) * u) * P ^ w := by ring
    rw [e'] at hzb
    exact le_of_mul_le_mul_right hzb w106157
  have w841092 : (d : ℝ) ≤ N₀ := by exact_mod_cast w490760
  have hu' : u ≤ μ ^ (1 / (N₀ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge' hμ0 hμ1 (by positivity)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast w110546) w841092
  calc ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := h1
    _ ≤ N₀ * (1 + B₁) * μ ^ (1 / (N₀ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right w841092 (by linarith)) hu' hu0 (by positivity)

end w439130.w893729.w303889
