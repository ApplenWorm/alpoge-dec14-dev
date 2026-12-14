module
public import P.M50496
public import P.M65979

@[expose] public section

namespace w387988.w875162.w947916

open w351061 Real Module NumberField
open scoped Classical

private lemma w367395 {z w : ℂ} (hzw : w * 108 ^ 3 = z ^ 3) :
    Real.log (1 + ‖z‖) ≤ 5 + Real.log (max 1 ‖w‖) / 3 := by
  have hn : ‖w‖ * 108 ^ 3 = ‖z‖ ^ 3 := by
    have := congrArg norm hzw
    simpa [norm_mul, norm_pow] using this
  have w333658 := norm_nonneg z
  set m := max 1 (‖z‖ / 108) with hm
  have h1 : 1 + ‖z‖ ≤ 109 * m := by
    have ha : 1 ≤ m := le_max_left _ _
    have hb : ‖z‖ / 108 ≤ m := le_max_right _ _
    rcases le_total ‖z‖ 108 with h | h
    · linarith
    · linarith
  have h3 : m ^ 3 = max 1 ‖w‖ := by
    rcases le_total ‖z‖ 108 with h | h
    · have hm' : m = 1 := max_eq_left (by rw [div_le_one (by norm_num)]; exact h)
      have hw : ‖w‖ ≤ 1 := by
        have : ‖z‖ ^ 3 ≤ 108 ^ 3 := pow_le_pow_left₀ w333658 h 3
        nlinarith
      rw [hm', max_eq_left hw]
      norm_num
    · have hm' : m = ‖z‖ / 108 := max_eq_right (by rw [one_le_div (by norm_num)]; exact h)
      have hw : 1 ≤ ‖w‖ := by
        have : (108 : ℝ) ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
        nlinarith
      rw [hm', max_eq_right hw, div_pow, ← hn]
      field_simp
  have w155656 : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have w463900 : Real.log (1 + ‖z‖) ≤ Real.log 109 + Real.log m := by
    rw [← Real.log_mul (by norm_num) w155656.ne']
    exact Real.log_le_log (by positivity) h1
  have hlm : Real.log m = Real.log (max 1 ‖w‖) / 3 := by
    rw [← h3, Real.log_pow]
    push_cast
    ring
  have w729677 : Real.log 109 ≤ 5 := by
    have w376287 : Real.log 109 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at w376287
    have := Real.log_two_lt_d9
    push_cast at w376287
    linarith
  linarith

private lemma w832131 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (MvPolynomial.rename f Q).support, |((MvPolynomial.rename f Q).coeff m : ℝ)| =
      ∑ m ∈ Q.support, |(Q.coeff m : ℝ)| := by
  rw [MvPolynomial.support_rename_of_injective hf, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
  · intro x _ y _ hxy
    exact Finsupp.mapDomain_injective hf hxy

private lemma w899150 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) : Q.totalDegree ≤ (MvPolynomial.rename f Q).totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hmem : Finsupp.mapDomain f m ∈ (MvPolynomial.rename f Q).support := by
    rw [MvPolynomial.support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have := MvPolynomial.le_totalDegree hmem
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at this


private lemma w035952 {F : Type} [Field F] [NumberField F] (x : F) :
    Height.logHeight₁ x = finrank ℚ F * ht x := by
  have : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht]
  field_simp

private lemma w153726 (w234977 : w554656) (w606282 : w978184)
    (w842082 : w132590) (w497603 : w266523) (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ v864631) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hp : 3 ≤ p) (w779677 : w857836 L j Λ A)
    (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L)
    (w107972 : ∀ i, val i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      val i = Λ.weierstrassP (w734033 Λ h a) ∨
        val i = Λ.derivWeierstrassP (w734033 Λ h a))
    (hγ : ((γ : v864631) : ℂ) = MvPolynomial.aeval val P) (w528902 : γ ≠ 0) :
    -Real.log ‖((γ : v864631) : ℂ)‖ ≤
      finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * (finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3)) := by
  obtain ⟨M, _, c, β, w944725, hc, hβ, hinf, hfin⟩ := w497603 p L j Λ A hp w779677
  choose b w144491 w741248 using fun i => hβ (val i) (w107972 i)
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let _ : Algebra L M := (IntermediateField.inclusion w944725).toRingHom.toAlgebra
  let φ : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hφ : Function.Injective φ := fun x y hxy => Subtype.ext (Subtype.ext hxy)
  let α : s → M := fun i => b i
  have hγ' : MvPolynomial.aeval α Q = algebraMap L M γ := by
    apply hφ
    rw [show φ (algebraMap L M γ) = ((γ : v864631) : ℂ) from rfl, hγ, MvPolynomial.aeval_rename,
      MvPolynomial.map_aeval, MvPolynomial.aeval_def,
      RingHom.ext_int (φ.comp (algebraMap ℤ M)) (algebraMap ℤ ℂ)]
    exact congrArg (fun f => MvPolynomial.eval₂Hom (algebraMap ℤ ℂ) f Q) (funext fun i => w741248 i)
  have hc3 : c ^ 3 = algebraMap L M j := by
    apply hφ
    rw [map_pow, show φ (algebraMap L M j) = ((j : v864631) : ℂ) from rfl,
      show φ c = ((c : v864631) : ℂ) from rfl, hc]
    have hj := w779677.2.1
    field_simp
    linear_combination -hj
  have w944241 : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have w702812 : Height.logHeight₁ c = finrank ℚ M * ht j / 3 := by
    have := Height.logHeight₁_pow c 3
    rw [hc3, w035952, w428660] at this
    push_cast at this
    linarith
  have hE := w606282 M s α Q
  have hPl := w842082 M s α c (2 * p) (10 ^ 16) (by omega) (by norm_num)
    (fun v i => by have := hinf (b i) (w144491 i) v; push_cast; exact this)
    (fun v i => hfin (b i) (w144491 i) v)
  rw [hγ', w035952, w428660] at hE
  push_cast at hPl
  have w306891 : Real.log (10 ^ 16 : ℝ) ≤ 45 := by
    have h1 : Real.log (10 ^ 16 : ℝ) ≤ 64 * Real.log 2 := by
      calc Real.log (10 ^ 16 : ℝ) ≤ Real.log (2 ^ 64) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 64 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have w774704 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h2p : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by norm_cast; omega)
  set K := 45 + 6 * Real.log (2 * p) + 2 * ht j / 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hα : Height.logHeight (fun i : Option s => i.elim 1 α) ≤ finrank ℚ M * K := by
    rw [w702812] at hPl
    have w354342 : (finrank ℚ M : ℝ) * K = finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
        2 * (finrank ℚ M * ht j / 3) := by
      rw [hK]
      ring
    calc _ ≤ finrank ℚ M * (Real.log (10 ^ 16) + 6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := hPl
      _ = finrank ℚ M * Real.log (10 ^ 16) + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by ring
      _ ≤ finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by
            gcongr
      _ = _ := w354342.symm
  have w842001 : (0 : ℝ) ≤ Q.totalDegree := Nat.cast_nonneg _
  have w745764 : (finrank ℚ M : ℝ) * ht γ ≤ finrank ℚ M *
      (Real.log (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) + Q.totalDegree * K) := by
    nlinarith [mul_le_mul_of_nonneg_left hα w842001]
  have w047172 := le_of_mul_le_mul_left w745764 w944241
  have w056674 : ((γ : v864631) : ℂ) ≠ 0 := fun h0 => w528902 (Subtype.ext (Subtype.ext h0))
  have hinv := w234977 L γ⁻¹
  rw [← w035952, Height.logHeight₁_inv, w035952] at hinv
  have hcoe : (((γ⁻¹ : L) : v864631) : ℂ) = (((γ : L) : v864631) : ℂ)⁻¹ := by
    push_cast
    rfl
  rw [hcoe, norm_inv] at hinv
  have w800715 : -Real.log ‖((γ : v864631) : ℂ)‖ ≤ finrank ℚ L * ht γ := by
    rw [← Real.log_inv]
    exact (Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr w056674)) (le_max_right _ _)).trans hinv
  rw [w832131 Subtype.val_injective]
  have w795580 : (Q.totalDegree : ℝ) ≤ (MvPolynomial.rename Subtype.val Q).totalDegree := by
    exact_mod_cast w899150 Subtype.val_injective Q
  nlinarith [mul_le_mul_of_nonneg_left w047172 hd.le, mul_le_mul_of_nonneg_right w795580
    (mul_nonneg hd.le hK0)]

theorem w951715 : w419414 := by
  intro w234977 w606282 w842082 w497603 w686411 p _ L _ j Λ A l hp w418967 w779677 hl
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.mpr Module.finrank_pos
  have w774704 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w800614 : 0 ≤ Real.log p := Real.log_nonneg (by norm_cast; omega)
  have w954294 : 0 ≤ (finrank ℚ L : ℝ) * ht j := mul_nonneg (by linarith) w774704
  have w350140 : 0 ≤ (finrank ℚ L : ℝ) * Real.log p := mul_nonneg (by linarith) w800614
  rw [v563462] at hl
  have hG : Real.log (1 + ‖Λ.g₂‖) ≤ 5 + finrank ℚ L * ht j / 3 := by
    have h1 := w367395 w779677.2.1
    have h2 := w234977 L j
    linarith
  obtain ⟨hs1, w344415⟩ := w686411 Λ w418967 w779677.1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have hpos : 0 < 1 + ‖Λ.g₂‖ := by positivity
    have w739633 : Real.log 20 ≤ 4 := by
      have h1 : Real.log 20 ≤ 5 * Real.log 2 := by
        calc Real.log 20 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    calc ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ) := w344415
      _ = Real.exp (Real.log 20 + Real.log (1 + ‖Λ.g₂‖) / 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hpos]
        ring_nf
      _ ≤ Real.exp (l / 100) := Real.exp_le_exp.mpr (by nlinarith)
  · intro ι P val γ w107972 hγ w528902
    have h := w153726 w234977 w606282 w842082 w497603 p L j Λ A hp w779677 ι P val γ w107972 hγ w528902
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have w203211 : Real.log (2 * p) = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp0
    have h2 := Real.log_two_lt_d9
    have hK : finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3) ≤ l / 10 := by
      rw [w203211, hl]
      nlinarith
    have w795580 : (0 : ℝ) ≤ P.totalDegree := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hK w795580]

end w387988.w875162.w947916
