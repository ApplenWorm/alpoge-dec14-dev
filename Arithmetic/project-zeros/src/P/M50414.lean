module

public import P.M08949
public import P.M57710
public import P.M26423

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field.v690086 w920300.v850939.w750866

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def w521461 (D : w939313 F) (w162143 : ℕ) (η : ℝ) (w501155 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) : (L ≃ₐ[ℚ] L) → ℝ → ℝ :=
  w577524 η (w056662 (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ) w501155 num start

structure w929261 (D : w939313 F) (w162143 K0 : ℕ) (η β₀ : ℝ) : Prop where
  w890138 : 0 < η
  w131021 : ∀ n t k, D.g n t k ≤ n
  w102159 : ∀ n t b k, D.g' n t b k ≤ n
  g_supp : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w162143
  w045819 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < w162143
  w599225 : (w162143 : ℝ) * η ≤ β₀
  w002751 : β₀ ≤ Real.log 2
  w254236 : β₀ ≤ 1

theorem w137659 (D : w939313 F) (e : ι → F) (he : Function.Injective e)
    (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {w162143 K0 : ℕ} {η β₀ T : ℝ}
    (w112801 : w929261 D w162143 K0 η β₀) (sh : (L ≃ₐ[ℚ] L) → ℕ → ℝ) :
    ∑ b, w417772 sh K0 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) =
      (Fintype.card F : ℝ) ^ 2 * w417772 sh K0 T (w521461 L D w162143 η w501155 num start) := by
  classical
  rw [Fintype.sum_sum_type]
  have hball : ∀ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.w708367 (num k))),
      w417772 sh K0 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143)
        (.inr x)) = 0 := by
    rintro ⟨k, a, r, t⟩
    rw [w222096, w739900]
    have hz := fun τ : L ≃ₐ[ℚ] L => w058073 w112801.w890138 w112801.w599225
      (w112801.w045819 (num k) t (decide (τ = w501155 k))) (w112801.w102159 (num k) t (decide (τ = w501155 k)))
      (start k)
    exact w904759 sh T w112801.w002751 (fun τ u hu => (hz τ).2.2.2 u hu)
      (fun τ u hu => (hz τ).2.2.2 u hu)
  rw [Finset.sum_eq_zero (fun x _ => hball x), add_zero]
  have key := w769215 sh K0 T w112801.w890138 w112801.w002751 (fun n => Fin (D.w176945 n))
    (w067000 D w162143) D.ρ (fun n t j hj => w945869 w112801.w890138 w112801.w599225 (w112801.g_supp n t) j hj)
    (fun n t j => by
      show |(v952861 w162143 (D.g n t) j : ℝ)| ≤ n
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast w112801.w131021 n t ((w162143 : ℤ) - 1 - j)) w501155 num start e he
  calc ∑ w085426 : F × F, w417772 sh K0 T
        (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inl w085426))
      = ∑ w085426 : F × F, w417772 sh K0 T (w399389 e
          (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start) w085426) := by
        refine Finset.sum_congr rfl fun w085426 _ => ?_
        obtain ⟨a, b⟩ := w085426
        rw [w808662 L D e he w501155 num start w162143 η a b]
    _ = _ := by rw [w170099, key]; rfl

theorem w690123 (D : w939313 F) (e : ι → F) (he : Function.Injective e)
    (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {w162143 K0 : ℕ} {η β₀ T : ℝ}
    (w112801 : w929261 D w162143 K0 η β₀) (hT : 0 ≤ T) :
    ∃ E : ℝ, 0 ≤ E ∧
      E ≤ ∑ k, (Fintype.card F * D.Q (num k) * D.w708367 (num k) : ℕ) * (num k : ℝ) * β₀ *
        Real.exp (-((start k : ℝ) * η)) * Fintype.card (L ≃ₐ[ℚ] L) ∧
      ∑ b, w917169 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) =
        (Fintype.card F : ℝ) ^ 2 * w917169 T (w521461 L D w162143 η w501155 num start) + E := by
  classical
  have hL := fun i => w798709 L D w112801.w890138 w112801.w599225 w112801.w131021 w112801.g_supp w501155 num start T i
  have hB := w064946 L D e w501155 num start w112801.w890138 w112801.w599225 w112801.w102159 w112801.w045819 T
  refine ⟨∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.w708367 (num k))),
      w917169 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inr x)),
    Finset.sum_nonneg fun x _ => (hB x).1 hT, ?_, ?_⟩
  · calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.w708367 (num k))),
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η))) :=
          Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hB x).2.1
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  · rw [Fintype.sum_sum_type]
    congr 1
    calc ∑ w085426 : F × F, w917169 T
          (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inl w085426))
        = ∑ w085426 : F × F, w917169 T (w399389 e
            (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start) w085426) := by
          refine Finset.sum_congr rfl fun w085426 _ => ?_
          obtain ⟨a, b⟩ := w085426
          rw [w808662 L D e he w501155 num start w162143 η a b]
      _ = _ := by
          rw [w504958 T e _ fun i u => (hL i).1 u, w499940]
          rfl

theorem w904592 (D : w939313 F) (e : ι → F) (he : Function.Injective e)
    (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {w162143 K0 : ℕ} {η β₀ T : ℝ}
    (w112801 : w929261 D w162143 K0 η β₀) (hT : 0 ≤ T) :
    ∑ b, w917169 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) *
        v296260 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) ≤
      (Fintype.card F : ℝ) ^ 2 * (w917169 T (w521461 L D w162143 η w501155 num start) *
          v296260 T (w521461 L D w162143 η w501155 num start)) +
        ∑ k, (Fintype.card F * D.Q (num k) *
            (D.w176945 (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.w708367 (num k)) : ℕ) *
          (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) := by
  classical
  have hL := fun i => w798709 L D w112801.w890138 w112801.w599225 w112801.w131021 w112801.g_supp w501155 num start T i
  have hB := w064946 L D e w501155 num start w112801.w890138 w112801.w599225 w112801.w102159 w112801.w045819 T
  set cG := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with w344235
  set cF := (Fintype.card F : ℝ) with hcF
  have hc : cF ≠ 0 := by rw [hcF]; exact_mod_cast Fintype.card_ne_zero
  have hw : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) w112801.w890138.le) w112801.w599225
  rw [Fintype.sum_sum_type]
  have w706694 : ∑ w085426 : F × F, w917169 T
        (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inl w085426)) *
        v296260 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inl w085426)) ≤
      cF ^ 2 * (w917169 T (w521461 L D w162143 η w501155 num start) * v296260 T (w521461 L D w162143 η w501155 num start)) +
        ∑ k, cF * ((D.w176945 (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    have hm := w812770 T hT e he
      (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start)
      (fun i u => (hL i).1 u) (fun i u => (hL i).2.1 u)
    rw [w499940] at hm
    calc _ = ∑ w085426 : F × F, w917169 T (w399389 e
            (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start) w085426) *
          v296260 T (w399389 e
            (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start) w085426) := by
          refine Finset.sum_congr rfl fun w085426 _ => ?_
          obtain ⟨a, b⟩ := w085426
          rw [w808662 L D e he w501155 num start w162143 η a b]
      _ = cF ^ 2 * w701366 (fun w085426 => w917169 T (w399389 e
            (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start) w085426) *
          v296260 T (w399389 e
            (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start) w085426)) :=
          w170099 _
      _ ≤ cF ^ 2 * (w917169 T (w521461 L D w162143 η w501155 num start) *
            v296260 T (w521461 L D w162143 η w501155 num start) +
          ∑ i, cF⁻¹ * ∑ u, w917169 T (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ
              w501155 num start i u) * v296260 T (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143)
              D.ρ w501155 num start i u)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
          rw [mul_add, Finset.mul_sum]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]
          exact mul_le_mul_of_nonneg_left (hL i).2.2 (by positivity)
  have hball : ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.w708367 (num k))),
        w917169 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inr x)) *
        v296260 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inr x)) ≤
      ∑ k, ((Fintype.card F * D.Q (num k) * D.w708367 (num k) : ℕ) : ℝ) *
        (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.w708367 (num k))),
          cG ^ 2 * ((num x.1 : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start x.1 : ℝ) * η))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          obtain ⟨-, h1, h2⟩ := hB x
          calc _ ≤ |w917169 T (w986280 L η (w275428 D e num) (fun n => start n.1)
                  (w464526 L D num w501155 w162143) (.inr x)) * v296260 T (w986280 L η (w275428 D e num)
                  (fun n => start n.1) (w464526 L D num w501155 w162143) (.inr x))| := le_abs_self _
            _ = _ := abs_mul _ _
            _ ≤ (cG * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η)))) * (cG * (num x.1 * β₀)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) (Real.exp_pos _).le))
            _ = _ := by ring
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have heq : ∑ k, ((Fintype.card F * D.Q (num k) *
        (D.w176945 (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.w708367 (num k)) : ℕ) : ℝ) *
        (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) =
      ∑ k, cF * ((D.w176945 (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) +
        ∑ k, ((Fintype.card F * D.Q (num k) * D.w708367 (num k) : ℕ) : ℝ) *
          (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcF, w344235]
    push_cast
    ring
  rw [heq]
  linarith

theorem w832494 (D : w939313 F) (e : ι → F) (w501155 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) {w162143 K0 : ℕ} {η β₀ T : ℝ} (w112801 : w929261 D w162143 K0 η β₀) :
    ∑ b, w917169 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) =
      ∑ k, ∑ a : F, ∑ r : Fin (D.Q (num k)), ∑ ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, ∫ u in (0 : ℝ)..T,
          w697876 η (fun j => (w464526 L D num w501155 w162143 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  classical
  rw [w709112 L T η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143)
    (w402720 L D num w501155 start w112801.w890138 w112801.w599225 w112801.w131021 w112801.w102159 w112801.g_supp w112801.w045819)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem w380038 (D : w939313 F) (num start : ι → ℕ) (η : ℝ) :
    ∑ n : w351597 D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) =
      ∑ k, (Fintype.card F * D.Q (num k) * (D.w176945 (num k) + D.w708367 (num k)) : ℕ) *
        ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η))) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

open Classical in
theorem w436598 (D : w939313 F) (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {w162143 K0 K : ℕ}
    {η β₀ h x : ℝ} (w112801 : w929261 D w162143 K0 η β₀) (hx : 0 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + w162143 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k))) :
    w443879 h η K (start k) w162143 * ∑ ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, w189047.wt (w189047.w225257 (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ'))
          η (num k) 0 w162143 =
      h * x * ∑ ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
        ∫ u in (0 : ℝ)..Real.log x,
          w697876 η (fun j => (w464526 L D num w501155 w162143 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  obtain ⟨hle, hsupp⟩ := w029223 L D w112801.w131021 w112801.w102159 w112801.g_supp w112801.w045819 (num k)
    (w501155 k) ν τ'
  rw [w114092, w443879, mul_assoc, w247149 hx w112801.w890138 hK (hs k) _ hsupp hle, mul_assoc]

end w920300.v850939

