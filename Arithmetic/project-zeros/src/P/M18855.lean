module

public import P.M64602
public import P.M48857
public import P.M48539
public import P.M18924
public import P.M42143
public import P.M66954
public import P.M15506

@[expose] public section

namespace w883580

open Complex LSeries NumberField

open scoped Classical in
theorem w645951 (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → w238839 (w761053 L) (w844987 L) δ) :
    w937773 K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set w810378 : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have w281281 : w810378.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [w810378])
  have hm0 : 0 < m := Nat.card_pos
  have w143865 : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  obtain ⟨w555552, w430599, -⟩ := w001988 L
  have w506912 : ∀ p, ∑ c ∈ w810378, w761053 L c p ≤ 1 := fun p =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ w810378)
      fun c _ _ => w555552 c p).trans (w430599 p)
  have w830850 : ∀ c p, w761053 L c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c _ => w555552 c p) (Finset.mem_univ c)).trans (w430599 p)
  set D : ℕ := (discr L).natAbs
  have hD0 : D ≠ 0 := by simp [D, discr_ne_zero]
  set S : Finset ℕ := Finset.range (D + 1)
  set r : ℕ → ℝ := fun p => (w509079 K p : ℝ) with hr
  have w725415 : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ w810378, w761053 L c p := by
    intro p hp w105227
    exact w272371 L K hp (fun hd => w105227 (Int.natCast_dvd.1 hd))
  have hoff : ∀ p ∉ S, p.Prime → r p - n / m * ∑ c ∈ w810378, w761053 L c p = 0 := by
    intro p hpS hp
    have w105227 : ¬ p ∣ D := fun hd => hpS (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd)))
    rw [w725415 p hp w105227, sub_self]
  set w413455 : ℕ → ℂ := w392381 fun p => (w509079 K p : ℂ) with hfK
  set a : (L ≃ₐ[ℚ] L) → ℕ → ℂ := fun c => w392381 fun p => (w761053 L c p : ℂ) with ha
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ w810378, w761053 L c p : ℝ) : ℂ) with hg
  have w044020 : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hoff p hpS hp, ofReal_zero]
  have w877478 : ∀ p, p.Prime → ‖(w509079 K p : ℂ)‖ ≤ n + ∑ q ∈ S, r q := by
    intro p hp
    rw [norm_natCast]
    change r p ≤ _
    have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
    by_cases w105227 : p ∣ D
    · have hpS : p ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) w105227))
      have := Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) hpS
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [w725415 p hp w105227]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) hm1
      have := mul_le_mul_of_nonneg_left (w506912 p) (div_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg m))
      linarith
  have hab : ∀ c p, p.Prime → ‖(w761053 L c p : ℂ)‖ ≤ 1 := fun c p _ => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (w555552 c p)]
    exact w830850 c p
  have hsplit : logMul w413455 = (n / m : ℂ) • (∑ c ∈ w810378, logMul (a c)) + logMul (w392381 g) := by
    funext k
    simp only [logMul, hfK, ha, hg, w392381, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    split_ifs with hk
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  have w503084 : logMul (w392381 g) = w392381 fun p => log p * g p := by
    funext k
    simp only [logMul, w392381]
    split_ifs <;> simp
  have w660569 : ∀ p ∉ S, p.Prime → log p * g p = 0 := fun p hpS hp => by rw [w044020 p hpS hp, mul_zero]
  have hE : Differentiable ℂ (LSeries (logMul (w392381 g))) := by
    rw [w503084]
    exact w398077 w660569
  have hQ := w924064 L
  have w530868 := w001988 L
  have hcont : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧
        ∀ w : ℂ, 1 < w.re → G w = LSeries (logMul w413455) w - 1 / (w - 1) := by
    intro δ hδ w472162
    choose u hud hu using fun c =>
      w510574 w530868 hQ hδ w472162.le (h δ hδ w472162) c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ w810378, u c w + LSeries (logMul (w392381 g)) w, ?_, ?_⟩
    · exact ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hE.differentiableOn
    · intro w hw
      have hsa : ∀ c, LSeriesSummable (logMul (a c)) w := fun c =>
        w265192 (hab c) hw
      have hsg : LSeriesSummable (logMul (w392381 g)) w :=
        w265192 (w072643 w044020) hw
      have huc : ∀ c, LSeries (logMul (a c)) w = u c w + 1 / (n : ℂ) / (w - 1) := fun c => by
        have e1 := w024507 (fun k => (w761053 L c k * Real.log k : ℂ)) w
        have e2 := w872814 (w761053 L c)
        rw [hu c w hw, hcard, e1, show a c = w392381 fun k => (w761053 L c k : ℂ) from rfl, e2]
        ring
      rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) hsg, LSeries_smul,
        LSeries_sum fun c _ => hsa c]
      simp only [huc, Finset.sum_add_distrib, Finset.sum_const, w281281, nsmul_eq_mul]
      have hw1 : w - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast w143865.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
      ring
  obtain ⟨G, w779249, w927910⟩ := w025442 hcont
  obtain ⟨w767044, w061861, hζ⟩ := w191062 K
  have habs : abscissaOfAbsConv w413455 ≤ 1 := w202043 w877478
  refine w553426 K (P := LSeries w413455) (h := w767044) (G := G) w061861 w779249
    (fun w hw => ?_) (fun w hw => ?_)
  · have hd := LSeries_hasDerivAt (f := w413455) (s := w) (habs.trans_lt (by exact_mod_cast hw))
    convert hd using 1
    rw [w927910 w hw]
    ring
  · have w694113 := w024507 (fun k => (w509079 K k : ℂ)) w
    rw [hζ w hw, w694113]

end w883580
