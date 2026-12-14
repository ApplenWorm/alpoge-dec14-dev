import P.M39105

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {F : Type} [Field F]

def w650267 (D : ℕ) (p : F[X]) : w387038 F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def w986759 (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma w724846 (D k : ℕ) : w986759 D k 1 = k := by
  simp [w986759]

private lemma w264020 (D : ℕ) : Function.Injective (w986759 D) := fun j k h => by
  simpa [w724846] using congrArg (· 1) h

private lemma w008729 (D : ℕ) (p : F[X]) (k : ℕ) :
    (w650267 D p).coeff (w986759 D k) = p.coeff k := by
  classical
  rw [w650267, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if w986759 D j = w986759 D k then p.coeff j else 0) = p.coeff k
  simp_rw [(w264020 D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma w633221 (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, w986759 D k ≠ m) : (w650267 D p).coeff m = 0 := by
  classical
  rw [w650267, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma w285762 (D : ℕ) (p : F[X]) :
    (w650267 D p).support = p.support.map ⟨w986759 D, w264020 D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra w713276
    simp only [not_exists, not_and] at w713276
    refine h (w633221 D p fun k hk => ?_)
    subst hk
    exact w713276 k (by rwa [w008729] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [w008729]

theorem w566088 {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (w650267 D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem w831372 {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (w650267 D p) = p.eval₂ φ t := by
  rw [w650267, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem w082326 [NumberField F] (D : ℕ) (p : F[X]) :
    v088786 (w650267 D p) = ∑ k ∈ p.support, w351061.ht (p.coeff k) := by
  rw [v088786, w285762, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, w008729]

end w403962.w578840
