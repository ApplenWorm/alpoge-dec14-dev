module

public import P.M33940
public import P.M40556
public import P.M24226

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field.v690086

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure w939313 (F : Type) where
  w176945 : ℕ → ℕ
  w708367 : ℕ → ℕ
  Q : ℕ → ℕ
  g : ∀ n, Fin (w176945 n) → ℤ → ℕ
  g' : ∀ n, Fin (w708367 n) → Bool → ℤ → ℕ
  y : ∀ n, Fin (w176945 n) × Fin (Q n) → F
  w628853 : ∀ n, Function.Injective (y n)

def v952861 (w162143 : ℕ) (f : ℤ → ℕ) : ℕ → ℕ := fun j => f ((w162143 : ℤ) - 1 - j)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def w939313.ρ (D : w939313 F) (n : ℕ) (u : F) : Option (Fin (D.w176945 n)) :=
  if h : ∃ p, D.y n p = u then some (Classical.choose h).1 else none

abbrev w351597 (D : w939313 F) (num : ι → ℕ) : Type :=
  Σ k : ι, F × Fin (D.Q (num k)) × (Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k)))

abbrev w544783 (D : w939313 F) (num : ι → ℕ) : Type :=
  (F × F) ⊕ (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.w708367 (num k)))

def w275428 (D : w939313 F) (e : ι → F) (num : ι → ℕ) : w351597 D num → w544783 D num
  | ⟨k, a, r, .inl t⟩ => .inl (a, D.y (num k) (t, r) - a * e k)
  | ⟨k, a, r, .inr t⟩ => .inr ⟨k, a, r, t⟩

open Classical in
noncomputable def w464526 (D : w939313 F) (num : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L)) (w162143 : ℕ) :
    w351597 D num → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  | ⟨k, _, _, .inl t⟩ => fun τ => if τ = w501155 k then v952861 w162143 (D.g (num k) t) else fun _ => 0
  | ⟨k, _, _, .inr t⟩ => fun τ => v952861 w162143 (D.g' (num k) t (decide (τ = w501155 k)))

def w067000 (D : w939313 F) (w162143 : ℕ) (n : ℕ) (t : Fin (D.w176945 n)) (j : ℕ) : ℝ :=
  (v952861 w162143 (D.g n t) j : ℝ)

theorem w808662 (D : w939313 F) (e : ι → F) (he : Function.Injective e) (w501155 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (w162143 : ℕ) (η : ℝ) (a b : F) :
    w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inl (a, b)) =
      w399389 e (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start) (a, b) := by
  classical
  funext τ u
  simp only [w986280, w399389, w359749, Finset.sum_apply]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hex : ∃ p, D.y (num k) p = a * e k + b
  · obtain ⟨p₀, hp₀⟩ := hex
    have hρ : D.ρ (num k) (a * e k + b) = some p₀.1 := by
      unfold w939313.ρ
      rw [dif_pos ⟨p₀, hp₀⟩]
      have hc := Classical.choose_spec (⟨p₀, hp₀⟩ : ∃ p, D.y (num k) p = a * e k + b)
      rw [D.w628853 (num k) (hc.trans hp₀.symm)]
    rw [Finset.sum_eq_single (a, p₀.2, .inl p₀.1)]
    · have w465220 : w275428 D e num ⟨k, a, p₀.2, .inl p₀.1⟩ = .inl (a, b) := by
        simp [w275428, hp₀]
      rw [if_pos w465220, hρ]
      by_cases hτ : τ = w501155 k
      · subst hτ
        simp [w464526, w676364]
        try rfl
      · have hτ' : ¬w501155 k = τ := fun h => hτ h.symm
        simp [w464526, hτ, hτ', w697876]
    · rintro ⟨a', r, x⟩ _ w713276
      split_ifs with hb
      · exfalso
        apply w713276
        rcases x with t | t
        · simp only [w275428, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          have hy : D.y (num k) (t, r) = D.y (num k) p₀ := by
            rw [hp₀]; linear_combination hb2
          have := D.w628853 _ hy
          subst this
          rfl
        · simp [w275428] at hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hρ : D.ρ (num k) (a * e k + b) = none := by
      unfold w939313.ρ
      rw [dif_neg hex]
    rw [hρ, Finset.sum_eq_zero]
    · simp [w676364, w697876]
    · rintro ⟨a', r, x⟩ _
      split_ifs with hb
      · exfalso
        rcases x with t | t
        · simp only [w275428, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          exact hex ⟨(t, r), by linear_combination hb2⟩
        · simp [w275428] at hb
      · rfl

open Classical in
theorem w222096 (D : w939313 F) (e : ι → F) (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    (w162143 : ℕ) (η : ℝ) (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.w708367 (num k))) :
    w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inr ⟨k, a, r, t⟩) =
      fun τ u => w697876 η (fun j => (v952861 w162143 (D.g' (num k) t (decide (τ = w501155 k))) j : ℝ))
        (start k) u := by
  funext τ u
  simp only [w986280]
  rw [Finset.sum_eq_single_of_mem (⟨k, a, r, .inr t⟩ : w351597 D num)]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try rfl
  · intro n hn w713276
    exfalso
    apply w713276
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    have hn' := hn
    obtain ⟨k', a', r', x⟩ := n
    rcases x with t' | t'
    · simp [w275428] at hn'
    · simp only [w275428, Sum.inr.injEq] at hn'
      cases hn'
      rfl

theorem w956732 (D : w939313 F) (num : ι → ℕ) :
    Fintype.card (w351597 D num) =
      ∑ k, Fintype.card F * (D.Q (num k) * (D.w176945 (num k) + D.w708367 (num k))) := by
  simp [w351597, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum]

theorem w342649 (D : w939313 F) (num : ι → ℕ) :
    Fintype.card (w544783 D num) =
      Fintype.card F ^ 2 + ∑ k, Fintype.card F * (D.Q (num k) * D.w708367 (num k)) := by
  simp [w544783, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, sq]

theorem w831920 (D : w939313 F) (e : ι → F) (num : ι → ℕ) (b : w544783 D num) :
    (Finset.univ.filter fun n : w351597 D num => w275428 D e num n = b).card ≤ Fintype.card ι := by
  calc _ ≤ (Finset.univ : Finset ι).card := by
        have key : ∀ n n' : w351597 D num, w275428 D e num n = w275428 D e num n' → n.1 = n'.1 → n = n' := by
          intro n n' hb hk
          obtain ⟨k, a, r, x⟩ := n
          obtain ⟨k', a', r', x'⟩ := n'
          simp only at hk
          subst hk
          rcases x with t | t <;> rcases x' with t' | t'
          · simp only [w275428, Sum.inl.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, hb2⟩ := hb
            have := D.w628853 _ (sub_left_injective hb2)
            simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            rfl
          · simp [w275428] at hb
          · simp [w275428] at hb
          · simp only [w275428, Sum.inr.injEq] at hb
            cases hb
            rfl
        refine Finset.card_le_card_of_injOn (fun n => n.1) (fun _ _ => Finset.mem_univ _) ?_
        intro n hn n' hn' hk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn hn'
        exact key n n' (hn.trans hn'.symm) hk
    _ = Fintype.card ι := Finset.card_univ

theorem w734806 (D : w939313 F) (e : ι → F) (num : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L)) (w162143 : ℕ)
    (n n' : w351597 D num) (w713276 : n ≠ n') (hb : w275428 D e num n = w275428 D e num n') (τ : L ≃ₐ[ℚ] L)
    (h1 : ∃ j, w464526 L D num w501155 w162143 n τ j ≠ 0) (h2 : ∃ j, w464526 L D num w501155 w162143 n' τ j ≠ 0) :
    n.1 ≠ n'.1 ∧ w501155 n.1 = τ ∧ w501155 n'.1 = τ := by
  have hl : ∀ (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.w176945 (num k))),
      (∃ j, w464526 L D num w501155 w162143 ⟨k, a, r, .inl t⟩ τ j ≠ 0) → w501155 k = τ := by
    rintro k a r t ⟨j, hj⟩
    by_contra w713276
    have : τ ≠ w501155 k := fun h => w713276 h.symm
    simp [w464526, this] at hj
  obtain ⟨k, a, r, x⟩ := n
  obtain ⟨k', a', r', x'⟩ := n'
  rcases x with t | t <;> rcases x' with t' | t'
  · refine ⟨?_, hl k a r t h1, hl k' a' r' t' h2⟩
    intro hk
    simp only at hk
    subst hk
    apply w713276
    simp only [w275428, Sum.inl.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, hb2⟩ := hb
    have := D.w628853 _ (sub_left_injective hb2)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · simp [w275428] at hb
  · simp [w275428] at hb
  · simp only [w275428, Sum.inr.injEq] at hb
    cases hb
    exact absurd rfl w713276

end w920300.v850939
