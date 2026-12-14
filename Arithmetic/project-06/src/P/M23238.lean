import P.M40062

namespace w439130.w906888
open NumberField Polynomial Module w357961 w439130.D v896959

private lemma w158926 {K : Type} [Field K] [NumberField K] : w351061.ht (0 : K) = 0 := by
  simp [w351061.ht, Height.logHeight₁_zero]

private lemma w916164 {K : Type} [Field K] [NumberField K] : w351061.ht (-1 : K) = 0 := by
  simp [w351061.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma w552000 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ w351061.ht x := by
  unfold w351061.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w229109 {K : Type} [Field K] [NumberField K] (n : ℕ) : w351061.ht (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold w351061.ht
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma w684595 {K : Type} [Field K] [NumberField K] (l k : ℕ) :
    v088786 (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, v088786,
    MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using w229109 (K := K) l

private lemma w602543 (K : Type) [Field K] [NumberField K] : 1 ≤ w697787 K := by
  have h1 : 0 ≤ Real.log (finrank ℚ K) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ w836812 K := by
    unfold w836812
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  unfold w697787
  linarith

private lemma w237057 (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma v106699 (X : ℝ) (hX : 2 ≤ X) {a b n : ℕ} (hab : b ≤ a) (han : a + 1 ≤ n) :
    X ^ a + X ^ b ≤ X ^ n := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ n := pow_le_pow_right₀ hX1 han
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma w995070 (X Y : ℝ) (k : ℕ) (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    X ^ k * Y + 1 ≤ X ^ (k + 1) * Y := by
  have h1 : 1 ≤ X ^ k * Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hY
  have h2 : 2 * (X ^ k * Y) ≤ X * (X ^ k * Y) := by gcongr
  have h3 : X * (X ^ k * Y) = X ^ (k + 1) * Y := by ring
  linarith

private lemma w842215 (x Y hg hp : ℝ) (hx : 2 ≤ x) (hY : 1 ≤ Y)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x + 2) ^ 16 * Y + 1) + (x + 2) ^ 16 * Y + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x + 2) ^ 210 * Y := by
  have hm : (14 * x ^ 8 + x + 2) ^ 14 ≤ (x + 2) ^ 140 := by
    calc (14 * x ^ 8 + x + 2) ^ 14 ≤ ((x + 2) ^ 10) ^ 14 :=
          pow_le_pow_left₀ (by positivity) (w237057 x hx) 14
      _ = (x + 2) ^ 140 := by rw [← pow_mul]
  generalize w660390 : x + 2 = X at hm hg' ⊢
  have hX : 4 ≤ X := by linarith
  have h12 : X ^ 12 + 1 ≤ X ^ 13 := by
    have := w995070 X 1 12 (by linarith) le_rfl
    simpa using this
  have hΛ := w995070 X Y 16 (by linarith) hY
  have hL : X ^ 12 * (X ^ 16 * Y + 1) + X ^ 16 * Y + 1 ≤ X ^ 13 * (X ^ 17 * Y) := by
    have e : X ^ 12 * (X ^ 16 * Y + 1) + X ^ 16 * Y + 1 = (X ^ 12 + 1) * (X ^ 16 * Y + 1) := by ring
    rw [e]
    exact mul_le_mul h12 hΛ (by positivity) (by positivity)
  have hG : hg ≤ X ^ 170 * Y := by
    have h1 := mul_le_mul hm hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 17 * Y)) = X ^ 170 * Y := by ring
    linarith
  have hP : hp ≤ X ^ 5 * Y := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * Y := le_mul_of_one_le_right (by positivity) hY
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := v106699 X (by linarith) (a := 170) (b := 5) (n := 210) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Y)
  linarith

private lemma w816044 (x H F : ℝ) (hx : 2 ≤ x) (hH : 0 ≤ H) (hF : 1 ≤ F) :
    (x + 2) ^ 6 * (H + 1) ≤ (x + 2) ^ 210 * (H + F) := by
  have hX : 1 ≤ x + 2 := by linarith
  exact mul_le_mul (pow_le_pow_right₀ hX (by norm_num)) (by linarith) (by linarith) (by positivity)

private lemma w164377 (x H F t : ℝ) (hx : 2 ≤ x) (hH : 0 ≤ H) (hF : 1 ≤ F)
    (ht : t ≤ (x + 2) ^ 16 * (H + F) + 1) :
    (x + 2) ^ 6 * (H + 1 + t) ≤ (x + 2) ^ 210 * (H + F) := by
  generalize w660390 : x + 2 = X at ht ⊢
  have hX : 4 ≤ X := by linarith
  have hY : 1 ≤ H + F := by linarith
  have w306891 : 2 ≤ X ^ 16 := by
    calc (2 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w072291 : 2 * (H + F) ≤ X ^ 16 * (H + F) := mul_le_mul_of_nonneg_right w306891 (by linarith)
  have h2 : 2 * (X ^ 16 * (H + F)) ≤ X * (X ^ 16 * (H + F)) := by gcongr; linarith
  have e : X * (X ^ 16 * (H + F)) = X ^ 17 * (H + F) := by ring
  have hs : H + 1 + t ≤ X ^ 17 * (H + F) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ X ^ 6)
  have e2 : X ^ 6 * (X ^ 17 * (H + F)) = X ^ 23 * (H + F) := by ring
  have h3 : X ^ 23 * (H + F) ≤ X ^ 210 * (H + F) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem w778390 : w509947 := by
  intro w601432 hU w927910 hCF w115381 w886360 δ K _ _ i G H w795580 w534596 hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, w217862, hg2, w675291, w557215⟩ := w601432 δ K i G H w795580 w534596 hH
  obtain ⟨A, hA, w556729⟩ := w927910 K δ _ M i Ω C y hgen
  have w686524 : C.w332782 (w845435.v080867 ((algebraMap w845435.w340002 Ω).comp i) C.t y A /
      w845435.v080867 ((algebraMap w845435.w340002 Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := w556729
  set f : 𝓞 K →+* w845435.w340002 := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set w824670 : w845435.w340002[X] := M.Δ.map f with w588896
  have w526445 : w824670 ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset w845435.w340002 := w824670.roots.toFinset with hS
  have w609939 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e w330382 he
    have h0 := (hU K δ _ M i Ω C y v b e hgen w330382 he).1
    simp only [w845435.v080867, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots w526445, IsRoot.def, w588896, eval_map]
    exact h0
  have w779334 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have w279961 : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' w824670).trans ((natDegree_map_le (f := f)).trans w779334))
  obtain ⟨w413458, l, hl, hnorm⟩ := w115381 Ω C g _ S hg2 w675291 w217862 w686524 w609939
  have w168020 : C.v838020 ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := w413458.trans w168020
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.v838020 := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul w279961 w168020
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', w365541, w739744, w432456, w167635⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm w686524.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at w365541
  have w350689 : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have w270241 := w886360 K i Ω C _ (28 * δ ^ 9) l G' w350689 w413458 w365541 w686524.2.1 w432456 hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have hF := w602543 K
  have w152520 : 0 ≤ H := (w552000 _).trans (hH 0)
  refine ⟨C.v838020, w168020, G', 0, -1, _, w270241, ?_, ?_⟩
  · unfold w255201
    rw [w158926, w916164]
    have hp := w684595 (K := K) l (28 * δ ^ 9 - 1)
    have w033420 : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at w739744
    exact w842215 δ (H + w697787 K) _ _ hx2 (by linarith) w739744 (hp.trans w033420)
  · intro P hP j
    rcases w557215 P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (w816044 _ _ _ hx2 w152520 hF))
    · rcases w167635 t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (w164377 _ _ _ _ hx2 w152520 hF h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end w439130.w906888
