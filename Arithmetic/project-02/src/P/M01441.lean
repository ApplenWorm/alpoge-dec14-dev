import P.M83199
import P.M90990
import P.M61102

noncomputable section

open MvPolynomial

namespace w439130.w705092.w151119
open w579987 w508528

namespace w020340

abbrev w848456 : Type := Fin 3 ⊕ (Fin 3 →₀ ℕ)

abbrev v228379 : Type := MvPolynomial w848456 ℤ

def w819356 (i : Fin 3) : Fin 3 → v228379 := fun j => if j = i then 1 else X (Sum.inl j)

def w834734 (δ : ℕ) : w042895 v228379 :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (X (Sum.inr m))

def w733341 (i : Fin 3) (δ : ℕ) : Ideal v228379 :=
  Ideal.span (insert (eval (w819356 i) (w834734 δ))
    (Set.range fun j => eval (w819356 i) (pderiv j (w834734 δ))))

def specialize {R : Type} [CommRing R] (G : w042895 R) (x : Fin 3 → R) : v228379 →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim x fun m => G.coeff m)

private theorem w308826 {δ : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Finset.finsuppAntidiag Finset.univ δ ↔ m.degree = δ := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem w000502 {R : Type} [CommRing R] {δ : ℕ} {P : w042895 R}
    (hP : P.IsHomogeneous δ) :
    ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (P.coeff m) = P := by
  conv_rhs => rw [P.as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [w308826]
    by_contra h
    exact (mem_support_iff.mp hm) (hP.coeff_eq_zero h)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, monomial_zero]

private theorem w619188 {R : Type} [CommRing R] {δ : ℕ} (φ : v228379 →+* R) {P : w042895 R}
    (hP : P.IsHomogeneous δ) (hφ : ∀ m, m.degree = δ → φ (X (Sum.inr m)) = P.coeff m) :
    map φ (w834734 δ) = P := by
  conv_rhs => rw [← w000502 hP]
  simp only [w834734, map_sum, map_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ m (w308826.mp hm)]

private theorem w185281 {δ : ℕ} {m : Fin 3 →₀ ℕ} (hm : m.degree = δ) :
    (w834734 δ).coeff m = X (Sum.inr m) := by
  classical
  rw [w834734, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [w308826.mpr hm]

private theorem w450186 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : w042895 R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem w625359 {R : Type} [CommRing R] {δ : ℕ} {G : w042895 R} (x : Fin 3 → R)
    (hG : G.IsHomogeneous δ) : map (specialize G x) (w834734 δ) = G :=
  w619188 _ hG fun m _ => by simp [specialize]

theorem w299476 {R : Type} [CommRing R] {i : Fin 3} (G : w042895 R) {x : Fin 3 → R}
    (hx : x i = 1) (p : w042895 v228379) :
    specialize G x (eval (w819356 i) p) = eval x (map (specialize G x) p) := by
  have hc : specialize G x ∘ w819356 i = x := by
    funext j
    by_cases h : j = i
    · subst h; simp [w819356, hx]
    · simp [w819356, h, specialize]
  rw [w450186, hc]

def v431274 (i : Fin 3) (δ : ℕ) : v228379 →+* v228379 :=
  eval₂Hom (Int.castRingHom v228379) (Sum.elim (fun j => X (Sum.inl j))
    fun m => X (Sum.inr m) - (w130215 i δ (w834734 δ) (w819356 i)).coeff m)

theorem w832866 (δ : ℕ) : (w834734 δ).IsHomogeneous δ :=
  IsHomogeneous.sum _ _ _ fun _ hm => isHomogeneous_monomial _ (w308826.mp hm)

theorem w807162 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) :
    map (v431274 i δ) (w834734 δ) = w834734 δ - w130215 i δ (w834734 δ) (w819356 i) :=
  w619188 _ ((w832866 δ).sub (w907852 i _ _ hδ)) fun m hm => by
    simp [v431274, w185281 hm]

theorem w344037 (i j : Fin 3) (δ : ℕ) : v431274 i δ (w819356 i j) = w819356 i j := by
  by_cases h : j = i
  · simp [w819356, h]
  · simp only [w819356, h, ↓reduceIte, v431274, coe_eval₂Hom, eval₂_X, Sum.elim_inl]

private theorem w902250 (i : Fin 3) (δ : ℕ) : v431274 i δ ∘ w819356 i = w819356 i := by
  funext j
  exact w344037 i j δ

private theorem w100911 (i : Fin 3) (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (w130215 i δ (w834734 δ) (w819356 i)).coeff m ∈ w733341 i δ := by
  have w081924 : ∀ p q : w042895 v228379, (p + q).coeff m = p.coeff m + q.coeff m := fun p q => by simp
  rw [w130215, w081924, coeff_sum]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j _ => ?_)
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem w455460 (i : Fin 3) (δ : ℕ) (p : v228379) : p - v431274 i δ p ∈ w733341 i δ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [v431274]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, show p * X v - v431274 i δ p * v431274 i δ (X v) =
      (p - v431274 i δ p) * X v + v431274 i δ p * (X v - v431274 i δ (X v)) by ring]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases v with j | m
    · simp [v431274]
    · simpa [v431274] using w100911 i δ m

theorem w613140 {i j k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (hj : j ≠ i) (hk : k ≠ i) :
    v431274 i δ (eval (w819356 i) (pderiv j (pderiv k (w834734 δ)))) =
      eval (w819356 i) (pderiv j (pderiv k (w834734 δ))) := by
  rw [w450186, w902250, ← pderiv_map, ← pderiv_map, w807162 i hδ, map_sub, map_sub,
    w580540 δ _ _ hj hk, sub_zero]

theorem w094766 {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : w900539 δ Δ) : v431274 i δ (v080867 Δ (w834734 δ)) = 0 := by
  rw [← w319597, w807162 i hδ]
  have hp : w819356 i i = 1 := by simp [w819356]
  exact w620198 hΔ _ (w819356 i) i
    ((w832866 δ).sub (w907852 i _ _ hδ)) hp
    (w776765 δ _ hp) fun k hk => w551895 δ _ hp hk

private def w488467 (i : Fin 3) (δ : ℕ) : w042895 ℤ := X i ^ (δ - 2) * (X (i + 1) ^ 2 + X (i + 2) ^ 2)

theorem w529317 (i : Fin 3) {δ : ℕ} (hδ : 2 ≤ δ) :
    eval (w819356 i) (pderiv (i + 1) (pderiv (i + 1) (w834734 δ))) *
        eval (w819356 i) (pderiv (i + 2) (pderiv (i + 2) (w834734 δ))) -
      eval (w819356 i) (pderiv (i + 1) (pderiv (i + 2) (w834734 δ))) *
        eval (w819356 i) (pderiv (i + 2) (pderiv (i + 1) (w834734 δ))) ≠ 0 := by
  intro h
  let ψ : v228379 →+* ℤ := eval₂Hom (RingHom.id ℤ)
    (Sum.elim (fun _ => 0) fun m => (w488467 i δ).coeff m)
  have hT : (w488467 i δ).IsHomogeneous δ := by
    have h2 : δ = (δ - 2) + 2 := by omega
    rw [w488467]; conv_rhs => rw [h2]
    exact ((isHomogeneous_X_pow _ _).mul
      (((isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)))
  have w428092 : map ψ (w834734 δ) = w488467 i δ := w619188 ψ hT fun m _ => by simp [ψ]
  have w167635 : ψ ∘ w819356 i = fun j => if j = i then 1 else 0 := by
    funext j; by_cases hj : j = i
    · simp [w819356, hj]
    · simp [w819356, hj, ψ]
  have key : ∀ j k, ψ (eval (w819356 i) (pderiv j (pderiv k (w834734 δ)))) =
      eval (fun l => if l = i then 1 else 0) (pderiv j (pderiv k (w488467 i δ))) := by
    intro j k
    rw [w450186, w167635, ← pderiv_map, ← pderiv_map, w428092]
  have e := congrArg ψ h
  rw [map_sub, map_mul, map_mul, key, key, key, key, map_zero] at e
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp [w488467, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h1, h2, h12,
    h1.symm, h2.symm, h12.symm] at e

theorem w342792 {i : Fin 3} {δ : ℕ} {p : v228379} (hp : p ∈ w733341 i δ) :
    ∃ (a : v228379) (b : Fin 3 → v228379), p = eval (w819356 i) (w834734 δ) * a +
      ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (w819356 i) (pderiv j (w834734 δ)) * b j := by
  obtain ⟨a, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  have hi : w819356 i i = 1 := by simp [w819356]
  have euler : eval (w819356 i) (pderiv i (w834734 δ)) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      w819356 i j * eval (w819356 i) (pderiv j (w834734 δ)) = δ * eval (w819356 i) (w834734 δ) := by
    have e := congrArg (eval (w819356 i)) (w832866 δ).sum_X_mul_pderiv
    rw [map_sum, Fintype.sum_eq_add_sum_compl i, map_nsmul, nsmul_eq_mul] at e
    simp only [map_mul, eval_X, hi, one_mul] at e
    exact e
  refine ⟨a + c i * δ, fun j => c j - c i * w819356 i j, ?_⟩
  have hs : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (w819356 i) (pderiv j (w834734 δ)) *
      (c j - c i * w819356 i j) = ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * eval (w819356 i) (pderiv j (w834734 δ)) -
      c i * ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), w819356 i j * eval (w819356 i) (pderiv j (w834734 δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_eq_add_sum_compl i, hs]
  linear_combination (c i) * euler

end w020340

end w439130.w705092.w151119
