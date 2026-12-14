import P.M36312

namespace w439130.w906888

open Finset

private lemma w225556 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ w891010 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [w891010, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma w027250 {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma w299854 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def w854321 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma w650392 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ w891010 r m)
    (hν : ν ∈ w891010 r m) (h : w900437 i₁ i₂ ν μ) : w854321 m i₁ i₂ ν < w854321 m i₁ i₂ μ := by
  have hμm := (w225556.1 hμ).2
  have w329500 := (w225556.1 hν).2
  have hμ₁ := w027250 μ i₁
  have hμ₂ := w027250 μ i₂
  have hν₁ := w027250 ν i₁
  have hν₂ := w027250 ν i₂
  unfold w854321
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact w299854 (w299854 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact w299854 (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def w531304 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma w219262 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    w531304 i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [w531304, Finsupp.equivMapDomain_apply]

private lemma w096194 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (w531304 i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, w219262]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma w649409 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    w531304 i₁ i₂ (w531304 i₁ i₂ μ) = μ := by
  ext j
  simp [w219262]

private def w251991 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma w842693 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ w251991 r k ↔ μ.degree ≤ k := by
  simp only [w251991, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma w445345 (r k : ℕ) : (w251991 r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : w251991 r 0 ⊆ {0} := by
      intro μ hμ
      rw [w842693, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : w251991 r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ w251991 r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [w842693] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, w842693.2 hk⟩, by simp⟩
      · have w713276 : ∃ i, μ i ≠ 0 := by
          by_contra w264725
          simp only [not_exists, not_not] at w264725
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => w264725 i] at hk
          omega
        obtain ⟨i, hi⟩ := w713276
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have w081924 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have w795580 : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← w081924]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ w251991 r k := w842693.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using w081924
    calc (w251991 r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (w251991 r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma w263545 {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem w484591 : w566316 := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := w891010 r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have w195095 : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => w854321 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have w036682 : w854321 m i₁ i₂ μ = w854321 m i₁ i₂ ν := by
        rcases lt_trichotomy (w854321 m i₁ i₂ μ) (w854321 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (w299854 hlt (w195095 μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (w299854 hgt (w195095 ν hν)))
      have hc : code μ = code ν := by
        simp only [w036682] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact w299854 (w650392 hμ hν h) (w195095 ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (w531304 i₁ i₂) (w531304 i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [w225556, w096194]
      exact w225556.1 hμ
    · intro μ hμ
      rw [w225556, w096194]
      exact w225556.1 hμ
    · intro μ _
      exact w649409 i₁ i₂ μ
    · intro μ _
      exact w649409 i₁ i₂ μ
    · intro μ _
      rw [w096194, w219262, Equiv.swap_apply_right]
  · calc (w891010 r m).card ≤ (w251991 r m).card := by
          refine card_le_card fun μ hμ => w842693.2 ?_
          exact (w225556.1 hμ).2.le
      _ ≤ (r + 1) ^ m := w445345 r m
  · have hsub : (w891010 r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨w421773, w795580⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (w263545 w795580).symm⟩
      rw [mem_Ico, ← w795580]
      exact w225556.1 w421773
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem w722495 : w566316 := w484591

end w439130.w906888
