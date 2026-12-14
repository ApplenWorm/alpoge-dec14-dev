import P.M91209
import P.M81777
set_option autoImplicit false

namespace w341306
open w439130.w772194

theorem w880521 : w956144 → v801307 := by
  intro dom k E _ _ _ _ p M m j r x ξ t Δ Z X S w321856 hX ind hS
  obtain ⟨w121947, ⟨P, w188036, -, ker⟩, -⟩ := id w321856
  choose T hT using fun i => w816114.v989340 (Module.Basis.ofVectorSpace k ℂ) (S i)
  have w097175 : (w379750 P).Monic := w188036 ▸ Z.monic
  have w811915 : ∀ g : MvPolynomial (Fin p) k, w492717 ξ t (Polynomial.C g) = MvPolynomial.aeval ξ g := fun g => Polynomial.eval₂_C _ _
  have w109557 : MvPolynomial.aeval ξ Δ ≠ 0 := fun z => by
    have d : w379750 P ∣ w379750 (Polynomial.C Δ) := Polynomial.map_dvd _ ((ker _).1 ((w811915 Δ).trans z))
    rw [← w188036, show w379750 (Polynomial.C Δ) = Polynomial.C Z.w739387 from (Polynomial.map_C _).trans (congrArg _ w121947.symm)] at d
    have := Polynomial.natDegree_le_of_dvd d (Polynomial.C_ne_zero.2 Z.w176771)
    rw [Polynomial.natDegree_C] at this
    exact Z.degree_pos.not_ge this
  obtain ⟨f, li⟩ := w816114.v301926 (K := ℂ) w097175 ξ t (fun U => (ker U).1) ind (fun i => (hS i).1.trans_eq (congrArg _ w188036)) (fun a : Σ i, (T i).support => T a.1 a.2) fun i => by
    rw [hT i]
    exact sum_mem fun a m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a, m⟩, rfl⟩)
  refine ⟨_, li, fun a b O hO => ?_⟩
  show ∃ l, O.valuation (w492717 ξ t (T (f a).1 (f a).2) * x b ^ m) ≤ O.valuation ((Fin.cons 1 ξ : Fin (p + 1) → E) l ^ j)
  generalize f a = u
  obtain ⟨i, a⟩ := u
  obtain ⟨B, hB⟩ := (hS i).2
  obtain ⟨l, h⟩ := dom k E (Fin (p + 1)) (T i).support p ξ t Δ Z (fun a => Module.Basis.ofVectorSpace k ℂ a) (fun a => T i a * X b ^ m)
    (fun l => Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j)) (|B| * (p + 1 : ℕ) ^ j) w321856
    ((Module.Basis.ofVectorSpace k ℂ).linearIndependent.comp _ Subtype.val_injective) (fun q hq => by
      have e1 : ∑ a : (T i).support, Module.Basis.ofVectorSpace k ℂ a * w021680 (w379750 (T i a * X b ^ m)) q = w021680 (S i) q * w021680 (w379750 (X b)) q ^ m := by
        conv_rhs => rw [hT i, Finsupp.sum, ← Finset.sum_coe_sort, w021680, Polynomial.eval₂_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [w816114.w942729]
        simp only [w021680, w379750, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, MvPolynomial.eval_C, mul_assoc]
      have e2 : ∀ g : MvPolynomial (Fin p) k, w021680 (w379750 (Polynomial.C g : Polynomial (MvPolynomial (Fin p) k))) q = MvPolynomial.aeval q.1 g := fun g => by
        rw [w021680, w379750, Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.eval_map]; rfl
      have w694113 : MvPolynomial.aeval q.1 Δ = MvPolynomial.eval q.1 Z.w739387 := by rw [w121947, MvPolynomial.eval_map]; rfl
      beta_reduce
      rw [e1]
      refine (w816114.w236842 (x := fun b => w021680 (w379750 (X b)) q) hq.2 (hB q hq) b).trans_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
      beta_reduce
      rw [e2, map_mul, map_pow, map_pow, w694113, w816114.w376445]) a O hO
  refine ⟨l, le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 w109557)) m)⟩
  have e : w492717 ξ t (T i a * X b ^ m) = MvPolynomial.aeval ξ Δ ^ m * (w492717 ξ t (T i a) * x b ^ m) := by
    rw [mul_left_comm, ← mul_pow, ← hX b]
    exact (Polynomial.eval₂_mul _ _).trans (congrArg _ (Polynomial.eval₂_pow _ _ _))
  have h2 : O.valuation (w492717 ξ t (T i a * X b ^ m)) ≤ O.valuation (w492717 ξ t (Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j))) := h
  rw [e, w811915, map_mul (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), w816114.w376445, map_mul O.valuation (_ ^ m), map_mul O.valuation (_ ^ m), map_pow O.valuation _ m] at h2
  exact h2

end w341306
