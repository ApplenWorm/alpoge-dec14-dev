module
public import P.M49231

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w490492 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    w825106 A B ≤ w481203 f A B :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem w844021 {s : Set (ℤ × ℤ)} (c : ℝ)
    (h : ∀ t : Finset (ℤ × ℤ), ↑t ⊆ s → (t.card : ℝ) ≤ c) : s.Finite := by
  by_contra hs
  obtain ⟨t, w082701, ht⟩ := Set.Infinite.exists_subset_card_eq hs (⌊c⌋₊ + 1)
  have hc := h t w082701
  rw [ht] at hc
  push_cast at hc
  linarith [Nat.lt_floor_add_one c]

private theorem w518669 {X : ℝ} (hX : 0 < X) :
    (X ^ ((1 : ℝ) / 90)) ^ 14 * X ^ ((2 : ℝ) / 3) = X ^ ((37 : ℝ) / 45) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
  norm_num

private theorem w599870 {X : ℝ} (hX : 0 ≤ X) :
    (X ^ ((1 : ℝ) / 90)) ^ (-(1 : ℝ) / 36) = X ^ (-(1 : ℝ) / 3240) := by
  rw [← Real.rpow_mul hX]
  norm_num

theorem w728413 : w907894 := by
  intro w254330 w512655 C₁ C₂ w941219 w094007 w717415 f hf n X hX
  classical
  have w640087 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hsub : ∀ q ∈ w625010 f X, w102580 q.1 q.2 ∧ w160820 q.1 q.2 ≠ 0 ∧
      (w825106 q.1 q.2 : ℝ) ≤ X := fun q ⟨hr, hd, hc⟩ =>
    ⟨hr, hd, le_trans (by exact_mod_cast w490492 f q.1 q.2) hc⟩
  have hfin : (w625010 f X).Finite :=
    w844021 _ fun t ht => w941219 0 X hX t fun q hq => hsub q (ht hq)
  refine ⟨hfin, ?_⟩
  let low : ℤ × ℤ → Prop := fun q => ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2
  have hcard : ((w625010 f X).ncard : ℝ) =
      (hfin.toFinset.filter low).card + (hfin.toFinset.filter fun q => ¬ low q).card := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      ← Finset.card_filter_add_card_filter_not (s := hfin.toFinset) low]
    push_cast
    rfl
  set Y : ℝ := X ^ ((1 : ℝ) / 90) with w850221
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hYX : Y ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 : ℝ) / 90 ≤ 1)).trans_eq
      (Real.rpow_one X)
  have w800715 := w717415 f hf (3 * n + 2) X Y hY hYX (hfin.toFinset.filter low) fun q => by
    simp [low]
  have w539582 := w094007 n X hX (hfin.toFinset.filter fun q => ¬ low q) fun q hq => by
    obtain ⟨w569101, hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hd, hc⟩ := hsub q (hfin.mem_toFinset.mp w569101)
    exact ⟨hr, hd, hc, not_le.mp hq⟩
  have htail := (w254330 f hf).2 Y hY
  obtain ⟨-, hA₁, w664805, -⟩ := w512655 1 (Or.inl rfl)
  obtain ⟨-, hA₂, w196344, -⟩ := w512655 (-1) (Or.inr rfl)
  have w354342 : (5 : ℝ) / 6 + 3 / (((3 * n + 2 : ℕ) : ℝ) + 1) = 5 / 6 + 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  set E : ℝ := X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))
  have hle : ∀ a : ℝ, a ≤ 5 / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1) → X ^ a ≤ E :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hX ha
  have w096069 : Y ^ 14 * X ^ ((2 : ℝ) / 3) ≤ E := by
    rw [w850221, w518669 w640087]
    exact hle _ (by linarith)
  have w708934 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) = E := by
    rw [w850221, w599870 w640087.le, ← Real.rpow_add w640087]
    congr 1
    ring
  have hhead : Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6) ≤ E := by
    rw [w850221, w599870 w640087.le, ← Real.rpow_add w640087]
    exact hle _ (by linarith)
  have w469651 : X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) ≤ E := hle _ (by linarith)
  rw [w354342, mul_assoc _ (X ^ _) (Y ^ _), w708934] at w800715
  have hmid : |w191135 * ((∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, w571709 f m) -
      ∏' p : Nat.Primes, w009727 f p) * X ^ ((5 : ℝ) / 6)| ≤ 2 * w104785 * E := by
    have hT : 0 ≤ w191135 := by unfold w191135; linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (Real.rpow_nonneg w640087.le _)]
    calc w191135 * |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, w571709 f m) -
          ∏' p : Nat.Primes, w009727 f p| * X ^ ((5 : ℝ) / 6)
        ≤ 2 * (w104785 * Y ^ (-(1 : ℝ) / 36)) * X ^ ((5 : ℝ) / 6) := by
          gcongr
          unfold w191135
          linarith
      _ = 2 * w104785 * (Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6)) := by ring
      _ ≤ 2 * w104785 * E := mul_le_mul_of_nonneg_left hhead (by positivity)
  have w708374 := w539582.trans (mul_le_mul_of_nonneg_left w469651 (by positivity))
  rw [hcard, w199487]
  push_cast [w260675]
  rw [abs_le] at w800715 hmid ⊢
  constructor <;> nlinarith [w800715.1, w800715.2, hmid.1, hmid.2, w708374, w096069,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.filter (fun q => ¬ low q) hfin.toFinset).card : ℝ))]

end w387988.w007212
