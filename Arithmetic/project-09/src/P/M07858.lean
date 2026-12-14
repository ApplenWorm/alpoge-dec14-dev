import P.M82585

noncomputable section

namespace w439130.v861911.v006515

open MvPolynomial

namespace w001801

theorem w920072 {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {m E : ℕ}
    (hf : f.IsHomogeneous m) (w681542 : m ≤ E) (h : MvPolynomial σ R) :
    homogeneousComponent E (h * f) = homogeneousComponent (E - m) h * f := by
  have key : ∀ j, homogeneousComponent E (homogeneousComponent j h * f) =
      if j = E - m then homogeneousComponent j h * f else 0 := by
    intro j
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j h).mul hf))]
    split_ifs <;> first | rfl | omega
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.sum_mul, map_sum]
  simp_rw [key, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    rw [Finset.mem_range] at hmem
    omega

theorem w200663 {R : Type*} [CommSemiring R] {q D : ℕ} {h : MvPolynomial (Fin q) R}
    {μ : Fin q →₀ ℕ} (hμ : μ ∈ (homogeneousComponent D h).support) : μ ∈ w111896 q D := by
  rw [mem_support_iff, coeff_homogeneousComponent] at hμ
  have w795580 : μ.degree = D := by
    by_contra w713276
    simp [w713276] at hμ
  simp only [w111896, Finset.mem_map, Equiv.coe_toEmbedding, Finset.Nat.mem_antidiagonalTuple]
  exact ⟨μ, by rw [← Finsupp.degree_eq_sum]; exact w795580, Finsupp.equivFunOnFinite_symm_coe μ⟩

theorem w063937 {F ι : Type*} [Field F] {q : ℕ} (D : ℕ) (f : ι → MvPolynomial (Fin q) F)
    (h : MvPolynomial (Fin q) F) (a : ι) :
    homogeneousComponent D h * f a ∈
      Submodule.span F (Set.range fun p : w111896 q D × ι => monomial p.1.1 1 * f p.2) := by
  rw [as_sum (homogeneousComponent D h), Finset.sum_mul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have w239453 : monomial μ ((homogeneousComponent D h).coeff μ) * f a =
      (homogeneousComponent D h).coeff μ • (monomial μ 1 * f a) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [w239453]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨μ, w200663 hμ⟩, a), rfl⟩)

theorem w033226 {q : ℕ} (m : ℕ) (hq : 0 < q) : m ≤ w032286 q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  unfold w032286
  omega

end w001801

open w001801 in
theorem w723716 : w001801 := by
  intro hN q m ι F _ _ _ f hq hf w579418 g hg
  have : Infinite F := CharZero.infinite F
  obtain ⟨h, hsum⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN q m ι F f hf w579418 g hg)
  have w090448 : g = homogeneousComponent (w032286 q m) g := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hg)]
    simp
  rw [w090448, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [w920072 (hf a) (w033226 m hq)]
  exact w063937 _ f (h a) a

end w439130.v861911.v006515
