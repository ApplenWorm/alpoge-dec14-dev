module
public import P.M70210
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section
namespace w439130.w000119
open w357961 MvPolynomial NumberField

namespace w433849

variable {p : ℕ} [Fact p.Prime]

theorem w208252 {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : WittVector p (w080701.w702044 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hc : WittVector.constantCoeff ((n : WittVector p (w080701.w702044 p))) = (n : w080701.w702044 p) :=
    map_intCast _ _
  rw [WittVector.constantCoeff_apply] at hc
  rw [hc]
  intro h0
  exact h ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p n).1 h0)

theorem w017198 {R : Type} [CommRing R] {d : ℕ}
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) {x : R} {N : ℤ}
    (hx : ∏ i, σ i x = (N : WittVector p (w080701.w702044 p))) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) :
    IsUnit (σ i x) :=
  isUnit_of_dvd_unit (hx ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (w208252 hN)

theorem w603671 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : w009707 (map f G) 0 1 = f (w009707 G 0 1) := by
  rw [w009707, w009707, eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

theorem w507568 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : w193011 (map f G) = Polynomial.map f (w193011 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w193011]
  | add a b ha hb =>
    simp only [w193011] at ha hb ⊢
    rw [map_add, map_add, map_add, ha, hb, Polynomial.map_add]
  | mul_X a n ha =>
    simp only [w193011] at ha ⊢
    rw [map_mul, map_mul, map_mul, ha, Polynomial.map_mul, map_X, aeval_X, aeval_X]
    congr 1
    fin_cases n <;> simp

end w433849

theorem w127403 : w433849 := by
  intro hR F _ _ p _ d q σ hσ G s₀ n₀ M Δ w965044 u w hq hG hΔ w358853 hp
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  simp only [hpr.dvd_mul, not_or] at hp
  obtain ⟨⟨⟨hs, hn⟩, hM⟩, hN⟩ := hp
  have w818384 : ∀ i, IsUnit (σ i Δ) := w433849.w017198 σ (hσ Δ) hN
  have hlead : ∀ i, IsUnit (σ i (w009707 G 0 1)) := fun i => by
    have h := w818384 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have w826227 : ∀ i, IsUnit (σ i w965044) := fun i => by
    have h := w818384 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hroots := fun i => hR p q (map (σ i) G) hq (hG.map _)
    (by rw [w433849.w603671]; exact hlead i) (σ i w965044) (u.map (σ i)) (w.map (σ i)) (w826227 i)
    (by rw [w433849.w507568, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, w358853, Polynomial.map_C])
  choose θ hθ w293279 using hroots
  refine ⟨⟨fun i => σ i (w009707 G 0 1), θ, fun _ => ![(s₀ : WittVector p (w080701.w702044 p)), n₀, M], hlead, hθ,
    ?_⟩, fun i => ?_, fun i => rfl⟩
  · intro i c
    fin_cases c
    · exact w433849.w208252 hs
    · exact w433849.w208252 hn
    · exact w433849.w208252 hM
  · rw [w541013.v489398]
    dsimp only
    rw [← w433849.w603671]
    exact (w293279 i).symm

end w439130.w000119
