import Mathlib

set_option autoImplicit false
noncomputable section
open Finset
namespace w341306.w079599

theorem v498322 {T : Type} [Fintype T] (t : T) : ∃ (q : ℕ) (e : Fin (q + 1) → T), e 0 = t ∧ Function.Surjective e :=
  ⟨_, Fin.cons t (Fintype.equivFin T).symm, rfl, fun s => ⟨(Fintype.equivFin T s).succ, by simp⟩⟩

theorem top {k E : Type} [Field k] [Field E] [Algebra k E] (A : Subalgebra k E) [IsFractionRing A E] {G : Set E} (hG : Algebra.adjoin k G = A)
    {F : IntermediateField k E} (h : G ⊆ F) : F = ⊤ := by
  have : A ≤ F.toSubalgebra := hG.ge.trans (Algebra.adjoin_le h)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  exact div_mem (this a.2) (this b.2)

theorem w011199 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {s b u α z t : Γ} {m : ℕ} (hu : 0 < u) (h : s * (b * u) ^ (m + 1) ≤ (α * u) ^ m)
    (h' : z * t ≤ α * u) : s * z * t * b ^ (m + 1) ≤ α ^ (m + 1) := by
  have k : s * b ^ (m + 1) * u ≤ α ^ m := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hu m)
    rw [← mul_pow α]
    refine le_trans (le_of_eq ?_) h
    rw [mul_pow, pow_succ u]
    ac_rfl
  calc s * z * t * b ^ (m + 1) = s * b ^ (m + 1) * (z * t) := by ac_rfl
    _ ≤ s * b ^ (m + 1) * (α * u) := mul_le_mul' le_rfl h'
    _ = s * b ^ (m + 1) * u * α := by ac_rfl
    _ ≤ α ^ m * α := mul_le_mul' k le_rfl
    _ = _ := (pow_succ _ _).symm

theorem v044035 (k E J I : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] [Nonempty J] [Fintype I]
    (A : Subalgebra k E) [IsFractionRing A E] (τ : I → A) (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A) (b : J → A) (hA : A.FG)
    (h : ∀ j, b j ≠ 0 ∧ ∃ β, a j β ≠ 0) : ∃ (q : ℕ) (z : Fin (q + 1) → A) (M : ℕ) (X : Fin (M + 1) → A), (∀ i, X i ≠ 0) ∧
      IntermediateField.adjoin k (Set.range fun i => (X i : E) / X 0) = ⊤ ∧ z 0 ≠ 0 ∧ IntermediateField.adjoin k (Set.range fun i => (z i : E) / z 0) = ⊤ ∧
      (∀ W : (A →ₐ[k] ℂ) → ℝ, (∀ j, ∃ B : ℝ, ∀ φ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
        ∃ B : ℝ, ∀ φ, W φ * ∑ i, ‖φ (X i)‖ ^ 2 ≤ B * ∑ i, ‖φ (z i)‖ ^ 2) ∧
      ∀ (O : ValuationSubring E) (m : ℕ) (s : E), (∀ i, ∃ i', O.valuation (s * (X i : E) ^ (m + 1)) ≤ O.valuation (z i' : E) ^ m) → ∀ i j, ∃ β,
        O.valuation (s * (z 0 : E) * (τ i : A) * (b j : E) ^ (m + 1)) ≤ O.valuation (a j β : E) ^ (m + 1) := by
  classical
  obtain ⟨G, hG⟩ := hA
  choose hb β₀ h₀ using h
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨Λ, _, y, l₀, w223984, w766524, w649716⟩ : ∃ (Λ : Type) (_ : Fintype Λ) (y : Λ → A) (l₀ : Λ), y l₀ = 1 ∧ (∀ i, ∃ l, y l = τ i) ∧ ∀ g ∈ G, ∃ l, (y l : E) = g :=
    ⟨Option (I ⊕ G), inferInstance, fun o => o.elim 1 (Sum.elim τ fun g => ⟨g, hG.le (Algebra.subset_adjoin g.2)⟩), none, rfl,
      fun i => ⟨some (.inl i), rfl⟩, fun g hg => ⟨some (.inr ⟨g, hg⟩), rfl⟩⟩
  obtain ⟨P, hP⟩ : ∃ P : J → (∀ j, κ j) → A, ∀ j β, P j β = ∏ j' ∈ univ.erase j, a j' (β j') := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Z, sp⟩ : ∃ Z : Λ × (∀ j, κ j) → A, ∀ j l β, Z (l, β) = a j (β j) * (y l * P j β) :=
    ⟨fun t => y t.1 * ∏ j, a j (t.2 j), fun j l β => by
      rw [hP, mul_left_comm, mul_prod_erase univ (fun j => a j (β j)) (mem_univ j)]⟩
  obtain ⟨X, hX⟩ : ∃ X : J × Λ × (∀ j, κ j) → A, ∀ j l β, X (j, l, β) = b j * (y l * P j β) := ⟨fun t => b t.1 * (y t.2.1 * P t.1 t.2.2), fun _ _ _ => rfl⟩
  have up : ∀ j β γ, P j (Function.update β j γ) = P j β := fun j β γ => by
    rw [hP, hP]
    exact prod_congr rfl fun j' hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have P0 : ∀ j, P j β₀ ≠ 0 := fun j => by rw [hP]; exact prod_ne_zero_iff.2 fun j _ => h₀ j
  have w214124 : ∀ l, y l ≠ 0 → X (j₀, l, β₀) ≠ 0 := fun l hl => by rw [hX]; exact mul_ne_zero (hb _) (mul_ne_zero hl (P0 _))
  have ne : ∀ x : A, x ≠ 0 → (x : E) ≠ 0 := fun x hx => by simpa using hx
  obtain ⟨q, e, e0, w410163⟩ := v498322 (l₀, β₀)
  obtain ⟨M, f, w085608, fs⟩ := v498322 (⟨_, w214124 l₀ (w223984 ▸ one_ne_zero)⟩ : {t // X t ≠ 0})
  refine ⟨q, fun i => Z (e i), M, fun i => X (f i), fun i => (f i).2, top A hG fun g hg => ?_, ?_, top A hG fun g hg => ?_, fun W hB => ?_, fun O m s H i j => ?_⟩
  · obtain ⟨l, rfl⟩ := w649716 g hg
    by_cases hl : y l = 0
    · rw [hl]; exact zero_mem _
    obtain ⟨i, hi⟩ := fs ⟨_, w214124 l hl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨i, ?_⟩
    have := ne _ (hb j₀)
    have := ne _ (P0 j₀)
    simp only [hi, w085608, hX, w223984, MulMemClass.coe_mul, one_mul]
    field_simp
  · simp only [e0, sp j₀, w223984, one_mul]
    exact mul_ne_zero (h₀ _) (P0 _)
  · obtain ⟨l, rfl⟩ := w649716 g hg
    obtain ⟨i, hi⟩ := w410163 (l, β₀)
    refine IntermediateField.subset_adjoin _ _ ⟨i, ?_⟩
    have := ne _ (h₀ j₀)
    have := ne _ (P0 j₀)
    simp only [hi, e0, sp j₀, w223984, MulMemClass.coe_mul, one_mul]
    field_simp
  · choose B hB using hB
    refine ⟨∑ i, |B (f i).1.1| * Fintype.card (κ (f i).1.1), fun φ => ?_⟩
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    beta_reduce
    generalize (f i).1 = t
    obtain ⟨j, l, β⟩ := t
    have s : ∀ γ, ‖φ (a j γ)‖ ^ 2 * ‖φ (y l * P j β)‖ ^ 2 ≤ ∑ i, ‖φ (Z (e i))‖ ^ 2 := fun γ => by
      obtain ⟨i, hi⟩ := w410163 (l, Function.update β j γ)
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => ‖φ (Z (e i))‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
      rw [hi, sp j, up, Function.update_self, map_mul φ (a j γ), norm_mul, mul_pow]
    calc W φ * ‖φ (X (j, l, β))‖ ^ 2 = (W φ * ‖φ (b j)‖ ^ 2) * ‖φ (y l * P j β)‖ ^ 2 := by rw [hX, map_mul φ (b j), norm_mul]; ring
      _ ≤ (|B j| * ∑ γ, ‖φ (a j γ)‖ ^ 2) * ‖φ (y l * P j β)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((hB j φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (sq_nonneg _)
      _ = |B j| * ∑ γ, ‖φ (a j γ)‖ ^ 2 * ‖φ (y l * P j β)‖ ^ 2 := by rw [mul_assoc, sum_mul]
      _ ≤ |B j| * (Fintype.card (κ j) * ∑ i, ‖φ (Z (e i))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ fun γ _ => s γ).trans_eq (by rw [nsmul_eq_mul, card_univ])) (abs_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  · obtain ⟨v, w573381⟩ : ∃ v : Valuation A O.ValueGroup, ∀ x : A, O.valuation (x : E) = v x := ⟨O.valuation.comap (algebraMap A E), fun _ => rfl⟩
    have v0 : ∀ x : A, x ≠ 0 → 0 < v x := fun x hx => w573381 x ▸ zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 (ne x hx))
    have : ∀ j, Nonempty (κ j) := fun j => ⟨β₀ j⟩
    have : Nonempty Λ := ⟨l₀⟩
    choose β hβ using fun j => Finite.exists_max fun γ => v (a j γ)
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => v (y l)
    have pr : ∀ l' γ, v (y l' * P j γ) ≤ v (y l * P j β) := fun l' γ => by
      simp only [hP, map_mul, map_prod]
      exact mul_le_mul' (hl _) (prod_le_prod fun j' _ => hβ j' _)
    have w150855 : ∀ t, v (Z t) ≤ v (a j (β j)) * v (y l * P j β) := fun ⟨l', γ⟩ => by
      rw [sp j, map_mul]
      exact mul_le_mul' (hβ _ _) (pr _ _)
    have u0 : 0 < v (y l * P j β) := (v0 _ (mul_ne_zero (w223984 ▸ one_ne_zero) (P0 j))).trans_le (pr l₀ β₀)
    obtain ⟨i₁, hi⟩ := fs ⟨(j, l, β), by
      rw [hX]
      exact mul_ne_zero (hb j) fun e => by rw [e, map_zero] at u0; exact lt_irrefl _ u0⟩
    obtain ⟨i', H⟩ := H i₁
    obtain ⟨l', hl'⟩ := w766524 i
    refine ⟨β j, ?_⟩
    simp only [map_mul, map_pow, w573381, hi] at H ⊢
    rw [hX, map_mul] at H
    refine w011199 u0 (H.trans (pow_le_pow_left' (w150855 _) m)) (le_trans (le_of_eq ?_) (w150855 (l', β₀)))
    rw [← map_mul, e0, sp j, sp j, w223984, hl']
    congr 1
    ring

end w341306.w079599
