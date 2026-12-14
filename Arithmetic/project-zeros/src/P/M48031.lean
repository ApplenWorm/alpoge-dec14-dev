module

public import P.M82553
public import P.M51629
public import P.M04327

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w108736

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.w209100 w920300.Filter w920300.Filter.w052702

theorem w987949 {p : ℕ} [Fact p.Prime] (hW : w883580.w356041) {U : Set ℝ} (w287389 : U ⊆ v383305 p)
    {g : ℝ → ℝ} (hg : ∀ μ, μ ∉ U → g μ = 0) : ∫ μ, g μ ∂w099946 p = ∫ μ in U, g μ / μ := by
  have hIoo : ∀ μ ∈ U, 1 < μ ∧ μ < p := fun μ hμ => w883580.Cone.w150995 hW (w287389 hμ)
  rw [w883580.w203020 (fun μ hμ => hIoo μ (by by_contra h; exact hμ (hg μ h)))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ hμ => show (0 : ℝ) < μ by linarith [(hIoo μ hμ).1]) (fun μ hμ => ?_)
  rw [hg μ hμ.2, zero_div]

theorem w629275 {p : ℕ} [Fact p.Prime] (hW : w883580.w356041) {U : Set ℝ} (hU : MeasurableSet U)
    (w287389 : U ⊆ v383305 p) (f : ℝ → ℝ≥0) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p (U.indicator 1)) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold w025060
  rw [w987949 hW w287389 (g := fun μ => (w883580.v036057 p f μ : ℝ) * w883580.v036057 p (U.indicator 1) μ)
    (fun μ hμ => by simp [w883580.v036057, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [w883580.v036057, hμ, w287389 hμ]

theorem w399654 {p : ℕ} [Fact p.Prime] (hW : w883580.w356041) {U : Set ℝ} (hU : MeasurableSet U)
    (w287389 : U ⊆ v383305 p) (f : ℝ → ℝ≥0) :
    w025060 p (w883580.v036057 p (U.indicator 1)) (w883580.v036057 p f) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold w025060
  rw [w987949 hW w287389 (g := fun μ => (w883580.v036057 p (U.indicator 1) μ : ℝ) * w883580.v036057 p f μ)
    (fun μ hμ => by simp [w883580.v036057, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [w883580.v036057, hμ, w287389 hμ]

theorem w433347 {p : ℕ} [Fact p.Prime] (hW : w883580.w356041) {U : Set ℝ} (hU : MeasurableSet U)
    (w287389 : U ⊆ v383305 p) : w254600 p (w883580.v036057 p (U.indicator 1)) = ∫ μ in U, 1 / μ := by
  unfold w254600
  rw [w987949 hW w287389 (g := fun μ => (w883580.v036057 p (U.indicator 1) μ : ℝ))
    (fun μ hμ => by simp [w883580.v036057, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [w883580.v036057, hμ, w287389 hμ]

theorem w034712 {m n : ℕ} (h : m ≤ n) (c : ℝ) :
    ∑ j ∈ Finset.range n, (if j < m then c else 0) = m * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem w820170 (r : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range (r + 1), (a + b * i + c * (i : ℝ) ^ 2) =
      a * (r + 1) + b * (r * (r + 1) / 2) + c * (r * (r + 1) * (2 * r + 1) / 6) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem w370700 (r : ℕ) : (w625294 r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
  have e1 : (r + 1) * r = (r + 1).choose 2 * 2 := by
    have := Nat.add_one_mul_choose_eq r 1
    rwa [Nat.choose_one_right] at this
  have e2 : (r + 2) * (r + 1).choose 2 = (r + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (r + 1) 2
  have w791086 : ((r : ℝ) + 1) * r = ((r + 1).choose 2 : ℝ) * 2 := by exact_mod_cast e1
  have w376330 : ((r : ℝ) + 2) * ((r + 1).choose 2 : ℝ) = ((r + 2).choose 3 : ℝ) * 3 := by exact_mod_cast e2
  have w009678 : ((r + 1).choose 2 : ℝ) = ((r : ℝ) + 1) * r / 2 := by linarith
  rw [w009678] at w376330
  unfold w625294
  linarith

theorem w462145 {p : ℕ} [Fact p.Prime] (hW : w883580.w356041) {U : Set ℝ} (hU : MeasurableSet U)
    (w287389 : U ⊆ v383305 p) {r n m k : ℕ} (hm : m ≤ r) (hmn : m ≤ n) (γ : ℝ → ℝ≥0) :
    w883580.Cone.v376252 p n (k • w883580.Cone.w398937 r γ) (w883580.v108763 m U) =
      m * (k * ∫ μ in U, (γ μ : ℝ) / μ) := by
  unfold w883580.Cone.v376252
  rw [← w034712 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · have w693883 : j < r := lt_of_lt_of_le hj hm
    rw [if_pos hj]
    simp only [w883580.v108763, if_pos hj, Pi.smul_apply, w883580.Cone.w398937, if_pos w693883]
    rw [w629275 hW hU w287389, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    simp [nsmul_eq_mul, mul_div_assoc]
  · rw [if_neg hj]
    simp [w883580.v108763, if_neg hj, w025060, w883580.v036057]

theorem w142586 {p : ℕ} [Fact p.Prime] (hW : w883580.w356041) {U : Set ℝ} (hU : MeasurableSet U)
    (w287389 : U ⊆ v383305 p) {n m : ℕ} (hmn : m ≤ n) :
    w883580.Cone.v296260 p n (w883580.v108763 m U) = m * ∫ μ in U, 1 / μ := by
  unfold w883580.Cone.v296260
  rw [← w034712 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [w883580.v108763, if_pos hj]
    exact w433347 hW hU w287389
  · rw [if_neg hj]
    simp [w883580.v108763, if_neg hj, w254600, w883580.v036057]

theorem w909389 {p : ℕ} [Fact p.Prime] (hW : w883580.w356041) {U : Set ℝ} (hU : MeasurableSet U)
    (w287389 : U ⊆ v383305 p) {n m : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (w883580.v108763 m U j)) (w883580.v036057 p fun μ => μ.toNNReal) =
      m * ∫ μ in U, μ / μ := by
  rw [← w034712 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [w883580.v108763, if_pos hj]
    rw [w399654 hW hU w287389]
    refine setIntegral_congr_fun hU (fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := by linarith [(w883580.Cone.w150995 hW (w287389 hμ)).1]
    simp only [Real.coe_toNNReal _ hμ0.le]
  · rw [if_neg hj]
    simp [w883580.v108763, if_neg hj, w025060, w883580.v036057]

theorem w532337 {U : Set ℝ} {m m' j j' : ℕ} (h : j < m → j' < m') (μ : ℝ) :
    w883580.v108763 m U j μ ≤ w883580.v108763 m' U j' μ := by
  unfold w883580.v108763
  by_cases h1 : j < m
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]
    exact zero_le

theorem w332535 (hW : w883580.w356041) {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {U : Set ℝ} (hU : MeasurableSet U)
    (w287389 : U ⊆ v383305 p) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) :
    w183652 p n (v993865 r r γ) (w908245 r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + w625294 r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      w362081 p n (v993865 r r γ) (w908245 r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - w625294 r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      w852782 p n (w908245 r U) = (w625294 r : ℝ) * ∫ μ in U, μ / μ ∧
      w790473 p n (w908245 r U) = (r : ℝ) * (r + 1) / 2 * ∫ μ in U, 1 / μ ∧
      w192414 n (w908245 r U) ∧ w948984 p (w908245 r U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold w183652
    have hi : ∀ i : Fin (r + 1), w883580.Cone.v376252 p n (v993865 r r γ i) (w908245 r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := fun i =>
      w462145 hW hU w287389 (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hrn) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        ((r : ℝ) ^ 2 + (-2 * r) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, w820170, w370700]
    ring
  · unfold w362081 w183652
    have hi : ∀ i : Fin (r + 1), w883580.Cone.v376252 p n (v993865 r r γ i) ((w908245 r U ∘ Fin.rev) i) =
        ((i : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := by
      intro i
      have hlt := i.isLt
      have w501435 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
      rw [Function.comp_apply]
      unfold w908245
      rw [w501435]
      exact w462145 hW hU w287389 (by omega) (by omega) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        (0 + (r : ℝ) * i + (-1) * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, w820170, w370700]
    ring
  · unfold w852782
    have hi : ∀ i : Fin (r + 1), w687699 r i * ∑ j ∈ Finset.range n,
        w025060 p (w883580.v036057 p (w908245 r U i j)) (w883580.v036057 p fun μ => μ.toNNReal) =
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ)) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, μ / μ) := fun i =>
      congrArg (w687699 r i * ·) (w909389 hW hU w287389 (le_trans (Nat.sub_le _ _) hrn))
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ) =
        ((r : ℝ) ^ 2 / 2 + (-3 * r / 2) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, μ / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, w820170, w370700]
    ring
  · unfold w790473
    have hi : ∀ i : Fin (r + 1), w883580.Cone.v296260 p n (w908245 r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, 1 / μ := fun i =>
      w142586 hW hU w287389 (le_trans (Nat.sub_le _ _) hrn)
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ =
        ((r : ℝ) + (-1) * i + 0 * (i : ℝ) ^ 2) * ∫ μ in U, 1 / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, w820170]
    ring
  · exact fun i => w003311 (le_trans (Nat.sub_le _ _) hrn) hU
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · exact w532337 (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ
    · exact w532337 (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ

end w920300.Filter.w108736
