import P.M39105

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

private lemma w158926 {K : Type} [Field K] [NumberField K] : w351061.ht (0 : K) = 0 := by
  simp [w351061.ht, Height.logHeight₁_zero]

private lemma w916164 {K : Type} [Field K] [NumberField K] : w351061.ht (-1 : K) = 0 := by
  simp [w351061.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma w552000 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ w351061.ht x := by
  unfold w351061.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w229109 {K : Type} [Field K] [NumberField K] (n : ℕ) :
    w351061.ht (n : K) ≤ n := by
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

private lemma w237057 (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma w779632 (x w396367 : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ w396367) :
    x + 2 ≤ x * w396367 + 2 ∧ 4 ≤ x * w396367 + 2 := by
  have : 0 ≤ x * (w396367 - 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma v106699 (X : ℝ) (hX : 2 ≤ X) {a b : ℕ} (hab : b ≤ a) (hac : a + 1 ≤ 200) :
    X ^ a + X ^ b ≤ X ^ 200 := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ 200 := pow_le_pow_right₀ hX1 hac
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma w126114 (X h : ℝ) (hX : 2 ≤ X) (hh : 0 ≤ h) :
    X ^ 14 * (h + 1) + 1 ≤ X ^ 15 * (h + 1) := by
  have h1 : 1 ≤ X ^ 14 * (h + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have h2 : 2 * (X ^ 14 * (h + 1)) ≤ X * (X ^ 14 * (h + 1)) := by gcongr
  have h3 : X * (X ^ 14 * (h + 1)) = X ^ 15 * (h + 1) := by ring
  linarith

private lemma w271435 (x X : ℝ) (hx : 2 ≤ x) (w912682 : x + 2 ≤ X) : (14 * x ^ 8 + x + 2) ^ 14 ≤
    X ^ 140 := by
  have h1 : 14 * x ^ 8 + x + 2 ≤ X ^ 10 :=
    (w237057 x hx).trans (pow_le_pow_left₀ (by linarith) w912682 10)
  calc (14 * x ^ 8 + x + 2) ^ 14 ≤ (X ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) h1 14
    _ = X ^ 140 := by rw [← pow_mul]

private lemma w503030 (x X : ℝ) (hx : 2 ≤ x) (w912682 : x + 2 ≤ X) : (x + 2) ^ 12 + 1 ≤
    X ^ 13 := by
  have h1 : (x + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) w912682 12
  have h2 : 2 * X ^ 12 ≤ X * X ^ 12 := by gcongr; linarith
  have h3 : 1 ≤ X ^ 12 := one_le_pow₀ (by linarith)
  have h4 : X * X ^ 12 = X ^ 13 := by ring
  linarith

private lemma w842215 (x w396367 h hg hp : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ w396367) (hh : 0 ≤ h)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x * w396367 + 2) ^ 14 * (h + 1) + 1) + (x * w396367 + 2) ^ 14 * (h + 1) + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x * w396367 + 2) ^ 200 * (h + 1) := by
  obtain ⟨w912682, w284504⟩ := w779632 x w396367 hx hd
  generalize x * w396367 + 2 = X at w912682 w284504 hg' ⊢
  have w420040 : 1 ≤ h + 1 := by linarith
  have hL : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 ≤
      X ^ 13 * (X ^ 15 * (h + 1)) := by
    have e : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1
        = ((x + 2) ^ 12 + 1) * (X ^ 14 * (h + 1) + 1) := by ring
    rw [e]
    exact mul_le_mul (w503030 x X hx w912682) (w126114 X h (by linarith) hh) (by positivity)
      (by positivity)
  have hG : hg ≤ X ^ 168 * (h + 1) := by
    have h1 := mul_le_mul (w271435 x X hx w912682) hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 15 * (h + 1))) = X ^ 168 * (h + 1) := by ring
    linarith
  have hP : hp ≤ X ^ 5 * (h + 1) := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * (h + 1) := le_mul_of_one_le_right (by positivity) w420040
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := v106699 X (by linarith) (a := 168) (b := 5) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h + 1)
  linarith

private lemma w816044 (x w396367 h : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ w396367) (hh : 0 ≤ h) :
    (x + 2) ^ 6 * (h + 1) ≤ (x * w396367 + 2) ^ 200 * (h + 1) := by
  obtain ⟨w912682, w284504⟩ := w779632 x w396367 hx hd
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact (pow_le_pow_left₀ (by linarith) w912682 6).trans (pow_le_pow_right₀ (by linarith) (by norm_num))

private lemma w164377 (x w396367 h t : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ w396367) (hh : 0 ≤ h) (w846707 : 0 ≤ t)
    (ht : t ≤ (x * w396367 + 2) ^ 14 * (h + 1) + 1) :
    (x + 2) ^ 6 * (h + 1 + t) ≤ (x * w396367 + 2) ^ 200 * (h + 1) := by
  obtain ⟨w912682, w284504⟩ := w779632 x w396367 hx hd
  generalize x * w396367 + 2 = X at w912682 w284504 ht ⊢
  have hΛ := w126114 X h (by linarith) hh
  have w420040 : h + 1 ≤ X ^ 15 * (h + 1) := le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by linarith))
  have w306891 : 2 * (X ^ 15 * (h + 1)) ≤ X * (X ^ 15 * (h + 1)) := by gcongr; linarith
  have e : X * (X ^ 15 * (h + 1)) = X ^ 16 * (h + 1) := by ring
  have hs : h + 1 + t ≤ X ^ 16 * (h + 1) := by linarith
  have w273365 : (x + 2) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by linarith) w912682 6
  have h1 := mul_le_mul w273365 hs (by positivity) (by positivity)
  have e2 : X ^ 6 * (X ^ 16 * (h + 1)) = X ^ 22 * (h + 1) := by ring
  have h2 : X ^ 22 * (h + 1) ≤ X ^ 200 * (h + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem w549000 : w809937 := by
  intro w601432 hU w927910 hCF w115381 w886360 δ K _ _ i G H w795580 w534596 hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, w217862, hg2, w675291, w557215⟩ := w601432 δ K i G H w795580 w534596 hH
  obtain ⟨A, hA, w556729⟩ := w927910 K δ _ M i Ω C y hgen
  have w686524 : C.w332782 (v080867 ((algebraMap w340002 Ω).comp i) C.t y A /
      v080867 ((algebraMap w340002 Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := w556729
  set f : 𝓞 K →+* w340002 := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set w824670 : w340002[X] := M.Δ.map f with w588896
  have w526445 : w824670 ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset w340002 := w824670.roots.toFinset with hS
  have w609939 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e w330382 he
    have h0 := (hU K δ _ M i Ω C y v b e hgen w330382 he).1
    simp only [v080867, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots w526445, IsRoot.def, w588896, eval_map]
    exact h0
  have w779334 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have w279961 : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' w824670).trans
        ((natDegree_map_le (f := f)).trans w779334))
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
  have w110546 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have w152520 : 0 ≤ H := (w552000 _).trans (hH 0)
  refine ⟨C.v838020, w168020, G', 0, -1, _, w270241, ?_, ?_⟩
  · rw [w158926, w916164]
    have hp := w684595 (K := K) l (28 * δ ^ 9 - 1)
    have w033420 : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at w739744
    exact w842215 δ (finrank ℚ K) H _ _ hx2 w110546 w152520 w739744 (hp.trans w033420)
  · intro P hP j
    rcases w557215 P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (w816044 _ _ _ hx2 w110546 w152520))
    · rcases w167635 t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (w164377 _ _ _ _ hx2 w110546 w152520 (w552000 t₀) h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end w403962.w578840
