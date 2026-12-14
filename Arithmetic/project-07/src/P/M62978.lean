module
public import P.M30230
public import P.M04040
public import P.M49236
public import P.M78025
public import P.M50014
public import P.M03933

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.w233111
open Polynomial NumberField Height Module Real

namespace w443222

variable {F : Type} [Field F] [NumberField F]

theorem w678115 (w : FinitePlace F) {x : F} (h : 1 < w x) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  rcases w439130.V.v756704.w569517 w439130.V.v756704.w441799 w hx with h0 | h0
  · have : 0 < log⁺ (w x) := by
      rw [posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg w x)]; exact h.le)]
      exact log_pos h
    linarith
  · exact h0

theorem w552892 (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (FinitePlace.pos_iff.2 hx)).2 h1
    have := w678115 w h2
    linarith [posLog_nonneg (x := w x)]
  · have := w678115 w h1
    linarith [posLog_nonneg (x := w x⁻¹)]

theorem w218536 (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F)
    (h : ∀ i ∈ s, w (g i) ≤ 1) : w (∑ i ∈ s, g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w862672 (w : FinitePlace F) {M : ℕ} (b : Fin M → F) (hb : ∀ j, w (b j) ≤ 1) (i : ℕ) :
    w ((w037055 b).coeff i) ≤ 1 := by
  rw [w037055, coeff_add, finsetSum_coeff]
  refine (w.add_le _ _).trans (max_le ?_ (w218536 w _ _ fun j _ => ?_))
  · rw [coeff_X_pow]
    split_ifs <;> simp
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hb j
    · simp

theorem w773484 (M : ℕ) : (w252984 M).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem w014720 (M : ℕ) : (w252984 M).natDegree = M := by
  rw [w252984, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem w186802 {M : ℕ} (b : Fin M → F) : (w252984 M).map (w515256 b) = w037055 b := by
  simp [w252984, w037055, Polynomial.map_sum, w515256]

theorem w263871 {M : ℕ} (b : Fin M → F) :
    resultant (w037055 b) (derivative (w037055 b)) = w515256 b (w764572 M) := by
  have w795580 : (w037055 b).natDegree = (w252984 M).natDegree := by
    rw [← w186802 b, (w773484 M).natDegree_map]
  have w237745 : (derivative (w037055 b)).natDegree = (derivative (w252984 M)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, w795580]
  rw [w764572, ← resultant_map_map (φ := w515256 b), ← derivative_map, w186802, w795580, w237745]

theorem w677909 {M : ℕ} (p : w039395 M) : ∃ A c : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F),
      logHeight₁ (w515256 b p) ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
  obtain ⟨c, hc⟩ := w439130.V.v992012.w561354 (ι := Fin M) (κ := Fin 2) ![p, 1] p.totalDegree (by
    intro j; fin_cases j <;> simp)
  refine ⟨p.totalDegree, c, Nat.cast_nonneg _, fun F _ _ b => ?_⟩
  have h1 := hc F b
  have e1 : (fun j => MvPolynomial.aeval b (![p, 1] j)) = ![w515256 b p, 1] := by
    ext j; fin_cases j <;> simp [w515256, MvPolynomial.aeval_def]
  have e2 : logHeight (fun o : Option (Fin M) => o.elim 1 b) ≤ ∑ j, logHeight₁ (b j) := by
    rw [← logHeight_comp_equiv (finSuccEquiv M)]
    refine (w439130.V.v992012.w243799 _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp [finSuccEquiv_zero, finSuccEquiv_succ]
  rw [e1, ← logHeight₁_eq_logHeight] at h1
  nlinarith [mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) p.totalDegree)]

theorem w320837 (x : F) : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h]
    simp

theorem w295333 (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

theorem w981883 (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x⁻¹) ≤ logHeight₁ x := by
  simpa [logHeight₁_inv] using w295333 x⁻¹

end w443222

theorem w584864 : w443222 := by
  classical
  intro N M hN hM
  obtain ⟨A, c, hA, hc⟩ := w443222.w677909 (w764572 M)
  refine ⟨1 + 2 * A + 2 * |c| + 2 * log ((N * M.factorial : ℕ) : ℝ), ?_⟩
  intro F _ _ b hsep
  have w083233 : (w037055 b).natDegree = M := by
    rw [← w443222.w186802 b, (w443222.w773484 M).natDegree_map,
      w443222.w014720]
  have hΔ : resultant (w037055 b) (derivative (w037055 b)) ≠ 0 :=
    resultant_ne_zero _ _ ((separable_def _).1 hsep)
  have w143865 : 0 < N * M.factorial := Nat.mul_pos hN (Nat.factorial_pos M)
  have hK : (((N * (w037055 b).natDegree.factorial : ℕ)) : F) ≠ 0 := by
    rw [w083233]
    exact_mod_cast w143865.ne'
  set Δ := resultant (w037055 b) (derivative (w037055 b)) with w963605
  set K : F := ((N * (w037055 b).natDegree.factorial : ℕ) : F) with w423438
  set g : FinitePlace F → ℝ := fun w => ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) +
    (log⁺ (w K) + log⁺ (w K⁻¹)) with w799495
  have hg0 : ∀ w, 0 ≤ g w := fun w => by
    have : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    simp only [w799495]
    linarith [posLog_nonneg (x := w Δ), posLog_nonneg (x := w Δ⁻¹), posLog_nonneg (x := w K),
      posLog_nonneg (x := w K⁻¹)]
  have hle : ∀ w : FinitePlace F,
      (if v407544 N (w037055 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ g w := by
    intro w
    split_ifs with w926297
    · exact hg0 w
    have hs : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    have p1 := posLog_nonneg (x := w Δ)
    have p2 := posLog_nonneg (x := w Δ⁻¹)
    have w042049 := posLog_nonneg (x := w K)
    have w182631 := posLog_nonneg (x := w K⁻¹)
    simp only [w799495]
    by_cases hb : ∀ j, w (b j) ≤ 1
    · by_cases hd : w Δ = 1
      · have hk : w K ≠ 1 := fun hk => w926297 ⟨w443222.w862672 w b hb, hd, hk⟩
        have := w443222.w552892 w hK hk
        linarith
      · have := w443222.w552892 w hΔ hd
        linarith
    · push Not at hb
      obtain ⟨j, hj⟩ := hb
      have h1 := w443222.w678115 w hj
      have h2 : log⁺ (w (b j)) ≤ ∑ j, log⁺ (w (b j)) :=
        Finset.single_le_sum (f := fun j => log⁺ (w (b j))) (fun _ _ => posLog_nonneg) (Finset.mem_univ j)
      linarith
  have hfin : ∀ x : F, Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) :=
    w443222.w320837
  have fb : Function.HasFiniteSupport fun w : FinitePlace F => ∑ j, log⁺ (w (b j)) :=
    Function.HasFiniteSupport.sum (fun j => hfin (b j)) Finset.univ
  have w373924 : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w Δ) + log⁺ (w Δ⁻¹) :=
    (hfin Δ).add (hfin Δ⁻¹)
  have w413455 : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w K) + log⁺ (w K⁻¹) :=
    (hfin K).add (hfin K⁻¹)
  have w026271 : Function.HasFiniteSupport fun w : FinitePlace F =>
      ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) := fb.add w373924
  have w890107 : Function.HasFiniteSupport g := w026271.add w413455
  have w239387 : Function.HasFiniteSupport fun w : FinitePlace F =>
      (if v407544 N (w037055 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    refine Set.Finite.subset w890107 fun w hw => ?_
    simp only [Function.mem_support] at hw ⊢
    intro h0
    have h1 := hle w
    have h2 : 0 ≤ (if v407544 N (w037055 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      split_ifs
      · exact le_rfl
      · exact Real.log_natCast_nonneg _
    exact hw (le_antisymm (h0 ▸ h1) h2)
  have hsum : ∑ᶠ w, g w = ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w Δ)) + ∑ᶠ w : FinitePlace F, log⁺ (w Δ⁻¹)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w K)) + ∑ᶠ w : FinitePlace F, log⁺ (w K⁻¹)) := by
    simp only [w799495]
    rw [finsum_add_distrib w026271 w413455, finsum_add_distrib fb w373924, finsum_add_distrib (hfin Δ) (hfin Δ⁻¹),
      finsum_add_distrib (hfin K) (hfin K⁻¹), finsum_sum_comm _ _ fun j _ => hfin (b j)]
  have hb : ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) ≤ ∑ j, logHeight₁ (b j) :=
    Finset.sum_le_sum fun j _ => w443222.w295333 (b j)
  have hD1 := w443222.w295333 Δ
  have w750152 := w443222.w981883 Δ
  have hK1 := w443222.w295333 K
  have hK2 := w443222.w981883 K
  have w361625 : logHeight₁ Δ ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
    rw [w963605, w443222.w263871]
    exact hc F b
  have w382148 : logHeight₁ K = finrank ℚ F * log ((N * M.factorial : ℕ) : ℝ) := by
    rw [w423438, w083233]
    exact w439130.w203918.w277137 F _ w143865
  have hS : 0 ≤ ∑ j, logHeight₁ (b j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hL : 0 ≤ log ((N * M.factorial : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hcd : c * finrank ℚ F ≤ |c| * finrank ℚ F := mul_le_mul_of_nonneg_right (le_abs_self c) hd
  refine (finsum_le_finsum w239387 w890107 hle).trans ?_
  rw [hsum]
  nlinarith [mul_nonneg (abs_nonneg c) hS, mul_nonneg hL hS, mul_nonneg hA hd, mul_nonneg (abs_nonneg c) hd]

end w439130.w642147.Frame.w233111
