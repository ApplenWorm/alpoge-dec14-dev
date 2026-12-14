import P.M83199
import P.M73469
import P.M90990
import P.M61102
import P.M01441

noncomputable section

open MvPolynomial

namespace w439130.w705092.w151119
open v349639 w579987 w508528 w020340

namespace w098467

abbrev w386538 : Type := MvPolynomial (Option w848456) ℤ

def w280741 (i : Fin 3) (δ : ℕ) : w042895 w386538 :=
  map (rename (some : w848456 → Option w848456)).toRingHom (w834734 δ - w130215 i δ (w834734 δ) (w819356 i))

def w837235 (i : Fin 3) (u : Fin 3 → ℤ) : Fin 3 → w386538 :=
  fun j => rename some (w819356 i j) + X none * (u j : w386538)

def w043798 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) : v228379 →+* w386538 :=
  eval₂Hom (Int.castRingHom w386538) (Sum.elim (fun j => X (some (Sum.inl j)))
    fun m => rename some (v431274 i δ (X (Sum.inr m))) - (w130215 i δ (w280741 i δ) (w837235 i u)).coeff m)

private lemma w450186 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]

private lemma w185281 (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (w834734 δ).coeff m = if m ∈ Finset.finsuppAntidiag Finset.univ δ then X (Sum.inr m) else 0 := by
  simp [w834734, coeff_monomial]

private lemma w402624 {A : Type} [CommRing A] {δ : ℕ} {p : MvPolynomial (Fin 3) A}
    (hp : p.IsHomogeneous δ) {m : Fin 3 →₀ ℕ} (hm : m ∉ Finset.finsuppAntidiag Finset.univ δ) :
    p.coeff m = 0 := by
  apply hp.coeff_eq_zero
  intro h
  apply hm
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, by simp⟩
  rw [← h, Finsupp.degree_eq_sum]

private lemma w045359 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) :
    (w043798 i δ u : v228379 → w386538) ∘ w819356 i = fun j => rename some (w819356 i j) := by
  funext j
  by_cases h : j = i <;> simp [w819356, h, w043798]

private lemma w933247 {i : Fin 3} {u : Fin 3 → ℤ} (hu : u i = 0) : w837235 i u i = 1 := by
  simp [w837235, w819356, hu]

private lemma w004350 (i : Fin 3) (u : Fin 3 → ℤ) :
    w837235 i u = (fun j => rename some (w819356 i j)) + (X none : w386538) • fun j => (u j : w386538) := by
  funext j
  simp [w837235]

private lemma w273319 (i : Fin 3) (δ : ℕ) :
    eval (fun j => rename some (w819356 i j)) (w280741 i δ) = 0 := by
  have h := w450186 (rename (some : w848456 → Option w848456)).toRingHom (w819356 i)
    (w834734 δ - w130215 i δ (w834734 δ) (w819356 i))
  rw [w776765 δ (w834734 δ) (by simp [w819356]), map_zero] at h
  exact h.symm

private lemma w927309 {i k : Fin 3} (δ : ℕ) (hk : k ≠ i) :
    eval (fun j => rename some (w819356 i j)) (pderiv k (w280741 i δ)) = 0 := by
  have h := w450186 (rename (some : w848456 → Option w848456)).toRingHom (w819356 i)
    (pderiv k (w834734 δ - w130215 i δ (w834734 δ) (w819356 i)))
  rw [w551895 δ (w834734 δ) (by simp [w819356]) hk, map_zero, ← pderiv_map] at h
  exact h.symm

private lemma w889855 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) : (w280741 i δ).IsHomogeneous δ :=
  ((w832866 δ).sub (w907852 i _ _ hδ)).map _

theorem w529001 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) :
    map (w043798 i δ u) (w834734 δ) =
      w280741 i δ - w130215 i δ (w280741 i δ) (w837235 i u) := by
  ext m
  have hB : (w280741 i δ).coeff m = rename some ((w834734 δ).coeff m -
      (w130215 i δ (w834734 δ) (w819356 i)).coeff m) := by
    simp [w280741, coeff_map]
  rw [coeff_map, coeff_sub, hB, w185281]
  split_ifs with hm
  · simp [w043798, v431274]
  · rw [w402624 (w907852 _ _ _ hδ) hm,
      w402624 (w907852 _ _ _ hδ) hm]
    simp

theorem w463561 {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : w900539 δ Δ) {u : Fin 3 → ℤ} (hu : u i = 0) : w043798 i δ u (v080867 Δ (w834734 δ)) = 0 := by
  rw [← w319597, w529001 hδ]
  exact w620198 hΔ _ (w837235 i u) i
    ((w889855 i hδ).sub (w907852 i _ _ hδ)) (w933247 hu)
    (w776765 δ _ (w933247 hu)) fun k hk => w551895 δ _ (w933247 hu) hk

private lemma w886947 {i : Fin 3} (u : Fin 3 → ℤ) (p : w042895 w386538)
    (hp : eval (fun j => rename some (w819356 i j)) p = 0) :
    eval (w837235 i u) p ∈ Ideal.span {(X none : w386538)} := by
  have h := w153982 p (fun j => rename some (w819356 i j)) (fun j => (u j : w386538)) (X none)
  rwa [← w004350, hp, sub_zero] at h

theorem w997296 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) (p : v228379) :
    w043798 i δ u p - rename some (v431274 i δ p) ∈ Ideal.span {(X none : w386538)} := by
  set J : Ideal w386538 := Ideal.span {(X none : w386538)}
  have hcoeff : ∀ m, (w130215 i δ (w280741 i δ) (w837235 i u)).coeff m ∈ J := by
    intro m
    rw [w130215, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_C_mul]
    refine J.add_mem (J.mul_mem_right _ (w886947 u _ (w273319 i δ)))
      (J.sum_mem fun j hj => J.mul_mem_right _ (w886947 u _ ?_))
    exact w927309 δ (by simpa using hj)
  have key : (Ideal.Quotient.mk J).comp (w043798 i δ u) =
      (Ideal.Quotient.mk J).comp (((rename (some : w848456 → Option w848456)).toRingHom).comp (v431274 i δ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (j | m)
      · simp [w043798, v431274]
      · simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq]
        simpa [w043798, v431274] using J.neg_mem (hcoeff m)
  have := congrArg (fun f => f p) key
  simp only [RingHom.comp_apply] at this
  rw [← Ideal.Quotient.eq]
  simpa using this

theorem w665117 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    w043798 i δ u (eval (w819356 i) (w834734 δ)) = - eval (w837235 i u) (w280741 i δ) +
      X none * ∑ j, (u j : w386538) * eval (w837235 i u) (pderiv j (w280741 i δ)) := by
  rw [w450186, w045359, w529001 hδ, map_sub, w273319, w874587,
    ← Finset.sum_compl_add_sum {i}]
  simp only [Finset.sum_singleton, hu, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  have h1 : rename some (w819356 i i) = (1 : w386538) := by simp [w819356]
  rw [h1, one_pow, mul_one]
  have h2 : ∀ j, rename some (w819356 i j) - w837235 i u j * 1 = -(X none * (u j : w386538)) := by
    intro j; simp [w837235]
  simp only [one_pow, one_mul, h2]
  rw [zero_sub, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w303382 {i k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) (hk : k ≠ i) :
    w043798 i δ u (eval (w819356 i) (pderiv k (w834734 δ))) =
      - eval (w837235 i u) (pderiv k (w280741 i δ)) := by
  rw [w450186, w045359, ← pderiv_map, w529001 hδ, map_sub, map_sub,
    w927309 δ hk, w022415 δ _ _ _ hk]
  simp [w819356]

end w098467

end w439130.w705092.w151119
