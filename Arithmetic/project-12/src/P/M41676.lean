module

public import P.M66245
public import P.M50913

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial
open Fintype (card)

namespace w701165

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, w619423⟩, hle⟩ := hG
  have w547274 : ∀ b, b + 1 ≤ G b := fun b =>
    ((Nat.le_succ (b + 1)).trans (Nat.le_self_pow (by omega) (b + 2))).trans (w619423 b)
  have w759487 : id ≤ G := fun b => (Nat.le_succ b).trans (w547274 b)
  calc G (g + 1) ≤ G (G g) := hmono (w547274 g)
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := by exact Function.id_le_iterate_of_id_le w759487 97 (G^[2] g)
    _ = G^[99] g := by rw [← Function.iterate_add_apply]
    _ ≤ G' g := hle g

theorem w936188 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    have aux : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, aux, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem w110889 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : w693344 D u ≠ 0) (i : Fin s) : u i ≠ 0 := fun h0 =>
  hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

end w701165

open w701165 in
theorem w223224 : w701165 := by
  intro G G' hG hL g X τ γ ι _ _ _ y c w hS η η' i₀ w240261 hη w018422 heq
  let E : w198150 := ⟨X.K, τ, y, hS.indep⟩
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η with hz
  have hcard := hS.card_le
  have hc : E.w889322 (g + 1) c :=
    ⟨by change card τ ≤ g + 1; omega, by omega, fun j => w968506 (Nat.le_succ g) (hS.size.1 j)⟩
  have w191572 : E.w889322 (g + 1) z := by
    refine ⟨by change card τ ≤ g + 1; omega, by simp; omega, fun o => ?_⟩
    cases o with
    | none => exact w968506 (Nat.le_succ g) (w240261 i₀).2
    | some i => exact w968506 (Nat.le_succ g) (w240261 i).1
  have w578199 : ¬ AlgebraicIndependent X.κ z := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hS.base] at w578199
  obtain ⟨P, hPb, hP0, j, hj⟩ := hL.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc w191572 w578199
  have w000881 : ∀ Q, w021680 c z Q = aeval (Sum.elim c z) Q := fun Q => by
    simp [w021680, aeval_eq_eval₂Hom, algebraMap_int_eq]
  have hc0 : ∀ a k, X.D a (c k) = 0 := fun a k =>
    X.vertical a (c k) (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have := w936188 (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at this
    simpa [hc0] using this.symm
  obtain ⟨w759487, w579418⟩ := w972680.w887317 X.D η η' i₀ hη w018422 heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (w579418 h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at w759487
    exact hnone ((mul_eq_zero.mp w759487).resolve_left (mul_ne_zero w018422 (w110889 X.D w018422 i₀)))
  refine ⟨P, w586498 (w499395 hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [w000881]; exact hP0
  · rw [w000881]; exact hnone
  · rw [w000881]; exact hsome
  · rw [w000881, w000881]; exact w759487


end w439130.V.w618655.Field
