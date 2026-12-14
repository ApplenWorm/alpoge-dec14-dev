module
public import P.M99642
public import P.M68039

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open NumberField MvPolynomial Module w439130.V w439130.V.w618655 Height

private theorem w479527 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (k : ℕ) :
    w (k : F) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (by simp))

private theorem w221047 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) :
    1 ≤ w467246 f g t :=
  Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_left _ _)

private theorem w651998 {F κ : Type} [Fintype κ] (f : F → ℝ) (hf : ∀ x, 0 ≤ f x) (g : ℕ) (t : κ → F) :
    Real.log (w467246 f g t) = g * ∑ q, Real.posLog (f (t q)) := by
  unfold w467246
  rw [Real.log_prod fun q _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Real.log_pow, Real.posLog_eq_log_max_one (hf _)]

private theorem w913570 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra w713276
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi w713276))

theorem w959417 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G) {F : Type} [Field F] [NumberField F] {κ : Type}
    [Fintype κ] (t : κ → F) (g m d N A : ℕ) (n : Fin N → ℕ)
    (ht : ∀ q, ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ v992012 g μ ∧ aeval (fun _ => t q) μ = 0)
    (hm : 2 ≤ m) (hκ : Fintype.card κ ≤ m) (hg : g ≤ m) (hd : d ≤ m) (hN : N ≤ m) (hn : ∀ j, 0 < n j ∧ n j ≤ m)
    (hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m) :
    (∀ v : InfinitePlace F, 1 ≤ (A : ℝ) * w467246 (fun x => v x) g t ^ d) ∧
    (∀ w : FinitePlace F, 1 ≤ ((∏ j, (w (n j : F))⁻¹) * w467246 (fun x => w x) g t) ^ d) ∧
    (Function.mulSupport fun w : FinitePlace F =>
      ((∏ j, (w (n j : F))⁻¹) * w467246 (fun x => w x) g t) ^ d).Finite ∧
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * w467246 (fun x => v x) g t ^ d) +
      ∑ᶠ w : FinitePlace F, Real.log (((∏ j, (w (n j : F))⁻¹) * w467246 (fun x => w x) g t) ^ d) ≤
      G^[20] (m + finrank ℚ F) := by
  classical
  have hw0 : ∀ (w : FinitePlace F) (x : F), 0 ≤ w x := fun w x => w.1.nonneg x
  have w961853 : ∀ (v : InfinitePlace F) (x : F), 0 ≤ v x := fun v x => v.1.nonneg x
  have w143865 : ∀ j, (n j : F) ≠ 0 := fun j => Nat.cast_ne_zero.2 (hn j).1.ne'
  obtain ⟨T, hT⟩ := w913570 (Sum.elim (fun j => (n j : F)) t)
  have hwn : ∀ w ∉ T, ∀ j, w (n j : F) = 1 := fun w hw j => hT w hw (Sum.inl j) (w143865 j)
  have hwt : ∀ w ∉ T, ∀ q, max 1 (w (t q)) = 1 := by
    intro w hw q
    by_cases h : t q = 0
    · simp [h]
    · rw [show w (t q) = 1 from hT w hw (Sum.inr q) h, max_self]
  have hinv : ∀ (w : FinitePlace F) j, 1 ≤ (w (n j : F))⁻¹ := fun w j =>
    (one_le_inv₀ (FinitePlace.pos_iff.2 (w143865 j))).2 (w479527 w _)
  have hK1 : ∀ w : FinitePlace F, 1 ≤ (∏ j, (w (n j : F))⁻¹) * w467246 (fun x => w x) g t := fun w =>
    one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun j _ => hinv w j) (w221047 _ _ _)
  have w040200 : ∀ w ∉ T, (∏ j, (w (n j : F))⁻¹) * w467246 (fun x => w x) g t = 1 := fun w hw => by
    simp [w467246, hwn w hw, hwt w hw]
  refine ⟨fun v => one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA.1) (one_le_pow₀ (w221047 _ _ _)),
    fun w => one_le_pow₀ (hK1 w), ?_, ?_⟩
  · refine T.finite_toSet.subset fun w hw => ?_
    by_contra w738511
    exact hw (by simp only [w040200 w w738511, one_pow])
  have toT : ∀ φ : FinitePlace F → ℝ, (∀ w ∉ T, φ w = 0) → ∑ᶠ w, φ w = ∑ w ∈ T, φ w := fun φ h =>
    finsum_eq_sum_of_support_subset φ fun w hw => by
      by_contra w738511
      exact hw (h w w738511)
  have w982678 : ∀ f : F → ℝ, 0 < w467246 f g t := fun f => lt_of_lt_of_le one_pos (w221047 _ _ _)
  have w618899 : ∀ w ∉ T, ∀ q, Real.posLog (w (t q)) = 0 := fun w hw q => by
    rw [Real.posLog_eq_log_max_one (hw0 w _), hwt w hw q, Real.log_one]
  have w933491 : ∀ v : InfinitePlace F, Real.log ((A : ℝ) * w467246 (fun x => v x) g t ^ d) =
      Real.log A + d * (g * ∑ q, Real.posLog (v (t q))) := fun v => by
    rw [Real.log_mul (Nat.cast_pos.2 (by omega)).ne' (pow_pos (w982678 _) _).ne', Real.log_pow,
      w651998 (fun x => v x) (fun x => w961853 v x)]
  have w660528 : ∀ w : FinitePlace F, Real.log (((∏ j, (w (n j : F))⁻¹) * w467246 (fun x => w x) g t) ^ d) =
      d * (∑ j, Real.log (w (n j : F))⁻¹ + g * ∑ q, Real.posLog (w (t q))) := fun w => by
    rw [Real.log_pow, Real.log_mul (lt_of_lt_of_le one_pos (Finset.one_le_prod₀ fun j _ => hinv w j)).ne'
      (w982678 _).ne', Real.log_prod fun j _ => (inv_pos.2 (FinitePlace.pos_iff.2 (w143865 j))).ne',
      w651998 (fun x => w x) (fun x => hw0 w x)]
  rw [finsum_congr w660528, Finset.sum_congr rfl fun v _ => by rw [w933491 v]]
  rw [toT _ fun w hw => by simp [hwn w hw, w618899 w hw]]
  have hq : ∀ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) + ∑ w ∈ T, Real.posLog (w (t q)) ≤
      2 * (g + 1) * finrank ℚ F := fun q => by
    obtain ⟨μ, hμ, hb, hr⟩ := ht q
    have h := w387988.w607049.w782690.w176798 μ hμ hb (t q) hr
    rwa [NumberField.logHeight₁_eq, toT _ fun w hw => w618899 w hw q] at h
  have hj : ∀ j, ∑ w ∈ T, Real.log (w (n j : F))⁻¹ = finrank ℚ F * Real.log (n j) := fun j => by
    have w709795 : (1 : ℝ) ≤ n j := by exact_mod_cast (hn j).1
    have h1 := NumberField.logHeight₁_eq ((n j : F)⁻¹)
    rw [Height.logHeight₁_inv, NumberField.logHeight₁_eq] at h1
    have e1 : ∀ v : InfinitePlace F, Real.posLog (v (n j : F)) = Real.log (n j) := fun v => by
      rw [InfinitePlace.map_natCast, Real.posLog_eq_log_max_one (by positivity), max_eq_right w709795]
    have e2 : ∀ v : InfinitePlace F, Real.posLog (v (n j : F)⁻¹) = 0 := fun v => by
      rw [map_inv₀, InfinitePlace.map_natCast, Real.posLog_eq_log_max_one (by positivity),
        max_eq_left (inv_le_one_of_one_le₀ w709795), Real.log_one]
    have w694113 : ∀ w : FinitePlace F, Real.posLog (w (n j : F)) = 0 := fun w => by
      rw [Real.posLog_eq_log_max_one (hw0 w _), max_eq_left (w479527 w _), Real.log_one]
    have w033666 : ∀ w : FinitePlace F, Real.posLog (w (n j : F)⁻¹) = Real.log (w (n j : F))⁻¹ := fun w => by
      rw [map_inv₀, Real.posLog_eq_log_max_one (inv_nonneg.2 (hw0 w _)), max_eq_right (hinv w j)]
    simp only [e1, e2, w694113, w033666, mul_zero, Finset.sum_const_zero, finsum_zero, add_zero, zero_add] at h1
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h1
    rw [← toT _ fun w hw => by rw [hwn w hw j, inv_one, Real.log_one]]
    exact h1.symm
  have s1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log A + d * (g * ∑ q, Real.posLog (v (t q)))) =
      finrank ℚ F * Real.log A + d * g * ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v _ => by ring
  have s2 : ∑ w ∈ T, (d : ℝ) * (∑ j, Real.log (w (n j : F))⁻¹ + g * ∑ q, Real.posLog (w (t q))) =
      d * ∑ j, ∑ w ∈ T, Real.log (w (n j : F))⁻¹ + d * g * ∑ q, ∑ w ∈ T, Real.posLog (w (t q)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w _ => by ring
  rw [s1, s2, Finset.sum_congr rfl fun j _ => hj j]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w304552 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hgm : (g : ℝ) ≤ m := by exact_mod_cast hg
  have hdm : (d : ℝ) ≤ m := by exact_mod_cast hd
  have w428159 : (Fintype.card κ : ℝ) ≤ m := by exact_mod_cast hκ
  have w194011 : (N : ℝ) ≤ m := by exact_mod_cast hN
  have hsq : ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) +
      ∑ q, ∑ w ∈ T, Real.posLog (w (t q)) ≤ m * (2 * (m + 1) * finrank ℚ F) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun q _ => hq q).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  have w496657 : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hsn : ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) ≤ m * (finrank ℚ F * m) := by
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (?_ : Real.log (n j) ≤ m) hD0).trans ?_
    · have h1 : (0 : ℝ) < n j := Nat.cast_pos.2 (hn j).1
      have h2 : (n j : ℝ) ≤ m := by exact_mod_cast (hn j).2
      exact (Real.log_le_log h1 h2).trans w496657
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
  have w826553 : Real.log A ≤ m * (3 * m + 2) := by
    have h1 : (0 : ℝ) < A := Nat.cast_pos.2 (by omega)
    have h2 : (A : ℝ) ≤ ((2 : ℝ) ^ (m + 2) * (m : ℝ) ^ 2) ^ m := by exact_mod_cast hA.2
    have hm1 : (0 : ℝ) < m := by linarith
    refine (Real.log_le_log h1 h2).trans ?_
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have w667311 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left w667311 (by linarith : (0 : ℝ) ≤ m + 2)]
  have w375690 : (0 : ℝ) ≤ d * g := by positivity
  have hbound : (finrank ℚ F : ℝ) * Real.log A + d * g * ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) *
      Real.posLog (v (t q)) + (d * ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) +
      d * g * ∑ q, ∑ w ∈ T, Real.posLog (w (t q))) ≤ finrank ℚ F * (5 * (m + 2) ^ 4) := by
    have a1 := mul_le_mul_of_nonneg_left w826553 hD0
    have a2 : (d : ℝ) * g * (∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) +
        ∑ q, ∑ w ∈ T, Real.posLog (w (t q))) ≤ m * m * (m * (2 * (m + 1) * finrank ℚ F)) :=
      (mul_le_mul_of_nonneg_left hsq w375690).trans (by gcongr)
    have a3 : (d : ℝ) * ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) ≤ m * (m * (finrank ℚ F * m)) :=
      (mul_le_mul_of_nonneg_left hsn (Nat.cast_nonneg _)).trans (by gcongr)
    have w560602 : m * (3 * m + 2) + m * m * (m * (2 * (m + 1))) + m * (m * m) ≤ 5 * ((m : ℝ) + 2) ^ 4 := by
      nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3, pow_nonneg hm0 4]
    have w531508 := mul_le_mul_of_nonneg_left w560602 hD0
    nlinarith [a1, a2, a3, w531508]
  refine hbound.trans ?_
  have hD : 1 ≤ finrank ℚ F := Module.finrank_pos
  have w083233 : finrank ℚ F * (5 * (m + 2) ^ 4) ≤ G^[20] (m + finrank ℚ F) := by
    set D := finrank ℚ F
    have e : (D + (m + 2)) ^ 5 = 5 * D * (m + 2) ^ 4 + (D ^ 5 + 5 * D ^ 4 * (m + 2) + 10 * D ^ 3 * (m + 2) ^ 2 +
        10 * D ^ 2 * (m + 2) ^ 3 + (m + 2) ^ 5) := by ring
    have w759487 : id ≤ G := fun b => (show b ≤ (b + 2) ^ (b + 2) from
      (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)
    calc D * (5 * (m + 2) ^ 4) = 5 * D * (m + 2) ^ 4 := by ring
      _ ≤ (D + (m + 2)) ^ 5 := by rw [e]; exact Nat.le_add_right _ _
      _ = (m + D + 2) ^ 5 := by ring
      _ ≤ (m + D + 2) ^ (m + D + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (m + D) := hG.2 (m + D)
      _ ≤ G^[20] (m + D) := by
        rw [show 20 = 19 + 1 from rfl, Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le w759487 19 (G (m + D))
  exact_mod_cast w083233

end w387988.w430892.w870462
