module

public import P.M83363
public import P.M31838

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Real w351061 Height w387988.w113691 w387988.w295499

variable {K : Type} [Field K] [NumberField K] {M : ℕ}

private lemma w455256 (x y : K) : ht (x - y) ≤ ht x + ht y + 1 :=
  (w727055 x y).trans (by linarith [log_two_lt_d9])

private lemma w780170 (f : Fin M → K) :
    ∑ p : Fin M × Fin M, ht (f p.1 - f p.2) ≤ 2 * M * w616154 f + M ^ 2 := by
  calc ∑ p : Fin M × Fin M, ht (f p.1 - f p.2)
      ≤ ∑ p : Fin M × Fin M, (ht (f p.1) + ht (f p.2) + 1) :=
        Finset.sum_le_sum fun p _ ↦ w455256 _ _
    _ = 2 * M * w616154 f + M ^ 2 := by
        simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          w616154, ← Finset.mul_sum]
        ring

private lemma w891017 (e e' : Fin M → K) :
    ∑ j, ht (w166727 e e' j) ≤
      (2 * M + 1) * (w616154 e + w616154 e') + 2 * M ^ 2 := by
  simp only [w166727, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h := w780170 e
  have h' := w780170 e'
  simp only [w616154] at h h' ⊢
  linarith

private lemma w208670 (e : Fin M → K) (x : K) :
    ∑ l, ht (w699512 e x l) ≤ (M + 1) * ht x + w616154 e + M := by
  simp only [w699512, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  calc ht x + ∑ a, ht (x - e a) ≤ ht x + ∑ a, (ht x + ht (e a) + 1) := by
        gcongr with a
        exact w455256 _ _
    _ = (M + 1) * ht x + w616154 e + M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, w616154]
        ring

private lemma w441119 : 0 ≤ log |(discr K : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem w374164 : w975217 := by
  intro w423081 w740289 G M t hM hG K _ _ e e' T hK he w681963 hT
  have w998494 : 2 * M ^ 2 + 3 * M + 2 ≤ w738265 M t := Nat.le_add_left _ _
  obtain ⟨x, w254762, hx, hS⟩ :=
    w423081 G (w738265 M t) M K e e' T hG w998494 (by rw [hK]; omega) hT
  refine ⟨x, w254762, hx, ?_⟩
  have hE := w740289 M K e e' x _ hM he w681963 hx hS
  have w463900 : ∀ y : K, logHeight₁ y = 2 * ht y := fun y ↦ by
    rw [ht, hK, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp only [w463900, ← Finset.mul_sum, hK, Nat.cast_ofNat] at hE
  have hP := w891017 e e'
  have hQ := w208670 e x
  set S := ht x + w616154 e + w616154 e'
  set A := ∑ j, ht (w166727 e e' j) + ∑ l, ht (w699512 e x l)
  set L := log |(discr K : ℝ)|
  have hL : 0 ≤ L := w441119
  have hS0 : 0 ≤ S := by
    have := w552000 x
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ w552000 (e a)
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ w552000 (e' a)
    simp only [S, w616154]
    linarith
  have hA : A ≤ (2 * M + 2) * S + (2 * M ^ 2 + M) := by
    have := w552000 x
    have : 0 ≤ w616154 e' := Finset.sum_nonneg fun a _ ↦ w552000 (e' a)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have hg : (w738265 M t : ℝ) = (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2) := by
    simp [w738265]
  have w038255 : (0 : ℝ) < t + 1 := by positivity
  have hg1 : (0 : ℝ) < w738265 M t + 1 := by positivity
  have h1 : A / (w738265 M t + 1) ≤ S / (t + 1) + 1 := by
    rw [div_le_iff₀ hg1]
    have hSt : S / (t + 1) * ((2 * M + 2) * (t + 1)) = (2 * M + 2) * S := by
      field_simp
    have : S / (t + 1) * ((2 * M + 2) * (t + 1)) ≤ S / (t + 1) * (w738265 M t + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hg]; nlinarith) (by positivity)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have h2 : L / (w738265 M t + 1) ≤ L / (t + 1) :=
    div_le_div_of_nonneg_left hL w038255 (by rw [hg]; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hsplit : 1 / ((w738265 M t : ℝ) + 1) * (2 * ∑ j, ht (w166727 e e' j) +
      2 * ∑ l, ht (w699512 e x l)) = 2 * (A / (w738265 M t + 1)) := by
    simp only [A]; ring
  have hgoal : 1 / ((t : ℝ) + 1) * (ht x + w616154 e + w616154 e' + L) =
      S / (t + 1) + L / (t + 1) := by
    simp only [S]; ring
  have w048693 : (0 : ℝ) ≤ G (w738265 M t) := Nat.cast_nonneg _
  have hL' : 0 ≤ L / (t + 1) := div_nonneg hL w038255.le
  rw [hgoal]
  push_cast
  linarith

end w387988.w623502
