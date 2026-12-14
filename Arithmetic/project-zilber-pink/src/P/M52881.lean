module

public import P.M22201
public import P.M36926

@[expose] public section

open Finset Polynomial

namespace w357961.w266676

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

noncomputable def w394463 {M N : Type} [DecidableEq N] [Zero N] (W : Finset V)
    (t : ∀ v, X v × M → N → ℚ[X]) (v : V)
    (a : X v × M) (b : X v × N) : ℚ[X] :=
  if v ∈ W then if b.1 = a.1 then t v a b.2 else 0 else if b = (a.1, 0) then 1 else 0

theorem w130436 {M N : Type} [Fintype N] [DecidableEq N] [Zero N] {W : Finset V} {q : V}
    (hq : q ∈ W) (t : ∀ v, X v × M → N → ℚ[X]) (T : (∀ v, X v) → ℚ) (x : ∀ v, X v × M) :
    ∑ z : ∀ v, X v × N, (∏ v, w394463 W t v (x v) (z v)) * C (w595371 T (w472680 (A := N) W) z) =
      (∑ ρ : N, ∏ v ∈ W, t v (x v) ρ) * C (T fun v => (x v).1) := by
  rw [sum_mul]
  refine (Fintype.sum_of_injective (fun ρ v => ((x v).1, if v ∈ W then ρ else 0))
    (fun ρ ρ' h => by simpa [hq] using congrFun h q) _ _ (fun z hz => ?_)
    fun ρ => by simp +contextual [w394463, w595371, w472680, Fintype.prod_ite_mem]).symm
  by_contra w713276
  have h1 : ∀ v, w394463 W t v (x v) (z v) ≠ 0 := fun v w573381 =>
    w713276 (by rw [prod_eq_zero (mem_univ v) w573381, zero_mul])
  have hu : ∀ u ∈ W, ∀ v ∈ W, (z u).2 = (z v).2 := by
    by_contra h
    exact w713276 (by simp [w595371, w472680, h])
  refine hz ⟨(z q).2, funext fun v => ?_⟩
  have h1 := h1 v
  by_cases w573381 : v ∈ W
  · have h3 : (z v).1 = (x v).1 := by
      by_contra h
      exact h1 (by simp [w394463, w573381, h])
    ext <;> simp [w573381, h3, hu v w573381 q hq]
  · have h3 : z v = ((x v).1, 0) := by
      by_contra h
      exact h1 (by simp [w394463, w573381, h])
    simp [w573381, h3]

noncomputable def w939384 {M : ℕ} (N D : ℕ) (q s₀ : V) (c : ∀ v, X v → Fin M) (v : V)
    (a : X v × Fin M) (ρ : Fin N) :
    ℚ[X] :=
  if v = q then C ((w891608 ρ).coeff (a.2 + D)) * Polynomial.X ^ (M - a.2) ^ 2
  else (if v = s₀ then C (v272779 ρ ^ (c v a.1 : ℕ)) *
      Polynomial.X ^ (c v a.1 * (M + 2 * D + (M - c v a.1))) else 1) *
    (v467792 D s₀ v a.2).comp (C (v272779 ρ) * Polynomial.X ^ (2 * (M - c v a.1)))

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem w823285 {M : ℕ} (N D : ℕ) {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S)
    (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) {τ : Fin M} (hτ : ∀ s ∈ S, c s (x s).1 = τ) (ρ : Fin N) :
    ∏ v ∈ insert q S, w939384 N D q s₀ c v (x v) ρ =
      C ((w891608 ρ).coeff ((x q).2 + D)) * Polynomial.X ^ (M - (x q).2) ^ 2 *
        (C (v272779 ρ ^ (τ : ℕ)) * Polynomial.X ^ (τ * (M + 2 * D + (M - τ))) *
          (∏ s ∈ S, v467792 D s₀ s (x s).2).comp (C (v272779 ρ) * Polynomial.X ^ (2 * (M - τ)))) := by
  rw [prod_insert hq, w939384, if_pos rfl, prod_congr rfl fun s hs' => by
    rw [w939384, if_neg (ne_of_mem_of_not_mem hs' hq), hτ s hs'], prod_mul_distrib, prod_ite_eq',
    if_pos hs, Polynomial.prod_comp]

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem w061046 {M : ℕ} {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S)
    (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) (hc : ∀ u ∈ S, ∀ v ∈ S, c u (x u).1 = c v (x v).1) {D : ℕ}
    (hD : D = (S.erase s₀).card * M) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin (2 * S.card * M + 1), ∏ v ∈ insert q S,
        w939384 (2 * S.card * M + 1) D q s₀ c v (x v) ρ).coeff i =
      if i = 2 * M * D + M ^ 2 then
        if (∀ u ∈ S, c u (x u).1 = (x q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 then 1 else 0
      else 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ s ∈ S, c s (x s).1 = τ := ⟨_, fun s h => hc s h s₀ hs⟩
  have h1 : (∏ s ∈ S, v467792 D s₀ s (x s).2).natDegree ≤ 2 * D := by
    subst hD
    exact w633808 hs _
  have hk := card_erase_add_one hs
  have hQ : (τ : ℕ) + (∏ s ∈ S, v467792 D s₀ s (x s).2).natDegree < 2 * S.card * M + 1 := by
    rw [← hk]
    nlinarith [τ.is_lt]
  rw [sum_congr rfl fun ρ _ => w823285 _ D hq hs c x hτ ρ,
    w963588 τ.is_lt.le (x q).2.is_lt.le _ hQ hi, ite_and, hD, w762471 hs]
  refine if_congr Iff.rfl (if_congr ⟨fun h u hu => (hτ u hu).trans (Fin.ext h),
    fun h => congrArg Fin.val ((hτ s₀ hs).symm.trans (h s₀ hs))⟩ (by congr) rfl) rfl

end w357961.w266676
