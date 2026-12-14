import P.M36312
import P.M91328

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial w589178

theorem w982355 : w924804 := by
  intro w459568 F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := w459568 F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have w262360 : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [w262360], by simp [w262360], fun i _ => by simp [w262360]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, w442679] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.w324956 '' {i₁}ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal (MvPolynomial (Fin r) F), L = low F r m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → MvPolynomial (Fin r) F,
      ∀ j, δ j = X j - C (a j) * X i₁ - x j := ⟨_, fun j => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → Fin r → MvPolynomial (Fin r) F,
      ∀ i j, e i j = aeval x (pderiv j (H i)) := ⟨_, fun i j => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → MvPolynomial (Fin r) F,
      ∀ j, k j = X j - x j - C (a j) * x i₁ := ⟨_, fun j => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin r) F, w = X i₁ - x i₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin r → MvPolynomial (Fin r) F,
      ∀ i, T i = δ i + ∑ j, e i j * δ j := ⟨_, fun i => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → MvPolynomial (Fin r) F,
      ∀ i, S i = C (a i) + ∑ j, e i j * C (a j) := ⟨_, fun i => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : MvPolynomial (Fin r) F, ε = ∑ j, e i₂ j * C (a j * (a i₂)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin r) F,
      u = C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin r → MvPolynomial (Fin r) F, ∀ i, q i = S i * u := ⟨_, fun i => rfl⟩
  have w560890 : ∀ i, N.w324956 i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [w197430 N i, hH i]; simp only [hai]
  have w348522 : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have w053627 : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have w424746 : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have w119855 : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have w167635 : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have w232560 : ∀ i, i ≠ i₁ → N.w324956 i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact w595919 (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr w348522)) 2).trans
        (w000209 I L)
    have h4 : N.w324956 i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [w560890 i, w167635, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have w912682 : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => w343155 _ (hx j).2.1
  have w775326 : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.w517867 i).1 μ hμ]; simp
  have w403411 : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra w713276
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => w713276 (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have w911673 := (N.w517867 i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have w069535 : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact w209113 x w912682 _ (w280846 _ (w775326 i) j)
  have w512981 : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have w454922 : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem w512981) m
  have w158765 : a i₂ ≠ 0 := by
    rw [hai]; exact w598553 _ (Real.exp A) (Real.exp_pos A) fun w => (N.w079752 w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ w158765, mul_one]
  have w240064 : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ w158765, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have w630199 : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [w424746 j]; ring
    rw [hT i, hsum, hS i, w424746 i]; ring
  have w182475 : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, w032021, w575166, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have w513829 : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.w324956 i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨w038255, w021880, w034343, w667763, w393177, w848249, w235210⟩ := w226915 m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at w038255 w021880 w034343 w667763
  rw [← hρ] at w667763
  have w846707 : 0 ≤ t := by rw [ht]; positivity
  have w401770 : 0 ≤ ρ := by rw [hρ]; positivity
  have w076856 : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w732227 : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have w552858 : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, w683979 ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have w820797 : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact w220405 _ _ fun w => (N.w079752 w).2
    · rw [hai]; exact (N.w256299 j hj).trans (by linarith [Real.exp_pos A])
  have w520090 : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.w256299 j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact w218787 _ _ (Real.exp_pos A) fun w => (N.w079752 w).1
  have w841737 : ∀ i j, w683979 ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact w857429 ℓ β t m x (H i) j w846707 w038255 hxn (w775326 i) (w403411 i) (w069535 i)
  have w227763 : ∀ j, w683979 ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := w344605 ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := w344605 ℓ (X j) (C (a j) * X i₁)
    have h3 := w072026 ℓ (C (a j)) (X i₁)
    rw [w273064] at h2; rw [w471545, w273064] at h3
    have h4 := mul_le_mul_of_nonneg_right (w820797 j) w076856
    linarith [hxn j]
  have w999132 : ∀ j, w683979 ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := w344605 ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := w344605 ℓ (X j) (x j)
    have h3 := w072026 ℓ (C (a j)) (x i₁)
    rw [w273064] at h2; rw [w471545] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have w629548 : ∀ j, w683979 ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (w820797 j) w846707
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, w552858]; ring
    linarith [w999132 j]
  have w277446 : w683979 ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, w683979 ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (w072026 ℓ _ _).trans ?_
      rw [w471545]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (w820797 j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, w732227, mul_one]
      exact mul_le_mul (w841737 i₂ j) h1 (house_nonneg _) w401770
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (w989170 ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have w916552 : w683979 ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have w333658 : 0 ≤ w683979 ℓ ε := w339589 ℓ ε
    have w922698 : w683979 ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, w683979 ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (w683979 ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, w683979 ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg w333658 n
      have hp : 0 ≤ w683979 ℓ ε ^ m := pow_nonneg w333658 m
      nlinarith
    calc w683979 ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ w683979 ℓ (C (a i₂)⁻¹) * w683979 ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          w072026 ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [w471545]
          refine mul_le_mul hinv ?_ (w339589 ℓ _) (by positivity)
          refine (w989170 ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← w797481 ℓ ε]
          exact w986550 ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → w683979 ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := w485813 ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [w471545] at h1
    have h2 : w683979 ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (w989170 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (w072026 ℓ _ _).trans
        (by rw [w471545]; exact mul_le_mul (w841737 i j) (w820797 j) (house_nonneg _) w401770))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := w520090 i hi
    linarith
  have w516914 : ∀ i, i ≠ i₂ → w683979 ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := w072026 ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) w916552 (w339589 ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, w732227] at h2
    linarith
  have w536135 : w683979 ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := w485813 ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : w683979 ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (w989170 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (w072026 ℓ _ _).trans
        (mul_le_mul (w841737 i₂ j) (w227763 j) (w339589 ℓ _) w401770))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right w848249 w076856]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right w667763 hD0
      nlinarith
    rw [Real.exp_add]
    linarith [w227763 i₂]
  have w310374 : ∀ i, i ≠ i₁ → i ≠ i₂ → w683979 ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 w264240
    rw [hΓ i hi1 w264240]
    have h1 := w485813 ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, w683979 ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := w344605 ℓ (e i j) (q i * e i₂ j)
      have h5 := w072026 ℓ (q i) (e i₂ j)
      have w911673 := mul_le_mul (w516914 i w264240) (w841737 i₂ j) (w339589 ℓ _) zero_le_one
      linarith [w841737 i j]
    have h2 : w683979 ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (w989170 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (w072026 ℓ _ _).trans
        (mul_le_mul (hc j) (w629548 j) (w339589 ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := w999132 i
    have h4 := mul_le_mul_of_nonneg_right (w520090 i w264240) w846707
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right w667763 w076856
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.w324956 i₁ = -δ i₁ := by
        rw [w032021, w560890 i₁, w119855, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (w348522 i₁)
    · rw [w575166, ← neg_sub]; exact neg_mem (w232560 i₂ h12.symm)
    · by_cases w264240 : i = i₂
      · rw [w264240, w575166, ← neg_sub]; exact w513829 (neg_mem (w232560 i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, w240064]; ring
        have w759487 : Γ i - N.w324956 i = -(N.w324956 i - T i) + q i * (N.w324956 i₂ - T i₂) - q i * N.w324956 i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi w264240, w182475 i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * w630199 i + q i * w630199 i₂ + q i * w053627 +
            w * hq'
        rw [w759487]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (w513829 (neg_mem (w232560 i hi)))
          (w513829 (Ideal.mul_mem_left _ _ (w232560 i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ w454922)))
  · rw [w032021]; linarith [hxn i₁]
  · rw [w575166]; exact w536135
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, w032021]; linarith [hxn i₁]
    · exact w310374 i hi1 hi


end w439130.w906888
