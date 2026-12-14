import P.M83199

noncomputable section

open MvPolynomial

namespace w439130.w705092.w151119.w438592.w868406.w863937

open w439130.w705092.w151119

private lemma w465852 {σ R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : B) (x : σ → B) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    w795580]
  ring

private lemma w319597 {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : w042895 B) : v080867 Δ (map f G) = f (v080867 Δ G) := by
  simp only [v080867, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ B)) (algebraMap ℤ C)]

private lemma w159768 {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    {P : MvPolynomial (Fin 3) B} {n : ℕ} (h : P.IsHomogeneous n) (c : C) (Y : Fin 3 → B) :
    aeval (c • fun k => f (Y k)) (map f P) = c ^ n * f (eval Y P) := by
  rw [w465852 (h.map f)]
  congr 1
  rw [aeval_def, eval₂_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem w030078 (hsq : w514921) {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : w900539 δ Δ) {A K : Type} [CommRing A] [Field K] (ι : A →+* K) {G : w042895 A}
    (hG : G.IsHomogeneous δ) {Y : Fin 3 → A} (hY : eval Y G = 0) {t : K}
    (ht : ∀ k, t * ι (eval Y (pderiv k G)) ∈ ι.range) (j : Fin 3) :
    (∃ (n : ℕ) (a : A), t ^ 2 * ι (v080867 Δ G) * ι (Y j) ^ n = ι a) ∧
      ∃ (n : ℕ) (a : A), t * ι (v080867 Δ G) * ι (Y j) ^ n = ι a := by
  by_cases h0 : ι (Y j) = 0
  · exact ⟨⟨1, 0, by simp [h0]⟩, ⟨1, 0, by simp [h0]⟩⟩
  have hu : IsUnit (ι (Y j)) := isUnit_iff_ne_zero.mpr h0
  let R := Localization.Away (Y j)
  let φ : R →+* K := IsLocalization.Away.lift (Y j) hu
  have hφ : ∀ a : A, φ (algebraMap A R a) = ι a := IsLocalization.Away.lift_eq (Y j) hu
  let u : R := IsLocalization.Away.invSelf (Y j)
  let x : Fin 3 → R := u • fun k => algebraMap A R (Y k)
  let w476069 : w042895 R := map (algebraMap A R) G
  let S : Subring K := φ.range
  have w538486 : ∀ a : A, ι a ∈ S := fun a => ⟨algebraMap A R a, hφ a⟩
  have w511682 : ∀ r : R, φ r ∈ S := fun r => ⟨r, rfl⟩
  have hx : x j = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, u]
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (Y j)
  have w564680 : ∀ k, w466165 w476069 x k = u ^ (δ - 1) * algebraMap A R (eval Y (pderiv k G)) := by
    intro k
    simp only [w466165, w476069, x]
    rw [pderiv_map, w159768 (algebraMap A R) hG.pderiv u Y]
  have w579418 : eval x w476069 = 0 := by
    have h := w159768 (algebraMap A R) hG u Y
    change (aeval x) w476069 = 0
    simp only [w476069, x]
    rw [h, hY, map_zero, mul_zero]
  let I : Ideal R := Ideal.span (Set.range (w466165 w476069 x))
  have w098712 := (hsq δ Δ hδ hΔ R w476069 x j I (hG.map _) hx (fun k => Ideal.subset_span ⟨k, rfl⟩)).1 w579418
  have w107972 : φ (v080867 Δ w476069) = ι (v080867 Δ G) := by
    simp only [w476069]
    rw [w319597, hφ]
  let T : Ideal R :=
    { carrier := {z | t * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (w511682 c) hz }
  let w074002 : Ideal R :=
    { carrier := {z | t ^ 2 * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (w511682 c) hz }
  have w153368 : I ≤ T := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show t * φ (w466165 w476069 x k) ∈ S
    rw [w564680, map_mul, map_pow, hφ, mul_left_comm]
    obtain ⟨a, ha⟩ := ht k
    refine S.mul_mem (S.pow_mem (w511682 u) _) ?_
    rw [← ha]
    exact w538486 a
  have w616677 : I ^ 2 ≤ w074002 := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    show t ^ 2 * φ (a * b) ∈ S
    have h1 : t * φ a ∈ S := w153368 ha
    have h2 : t * φ b ∈ S := w153368 hb
    rw [map_mul, show t ^ 2 * (φ a * φ b) = (t * φ a) * (t * φ b) by ring]
    exact S.mul_mem h1 h2
  have w632446 : t * φ (v080867 Δ w476069) ∈ S := w153368 (Ideal.pow_le_self two_ne_zero w098712)
  have w145499 : t ^ 2 * φ (v080867 Δ w476069) ∈ S := w616677 w098712
  rw [w107972] at w632446 w145499
  have w798851 : ∀ s ∈ S, ∃ (n : ℕ) (a : A), s * ι (Y j) ^ n = ι a := by
    rintro s ⟨r, rfl⟩
    obtain ⟨⟨a, ⟨y, hy⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Y j)) r
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hy
    refine ⟨n, a, ?_⟩
    have := congrArg φ (IsLocalization.mk'_spec R a (⟨Y j ^ n, hy⟩ : Submonoid.powers (Y j)))
    rw [map_mul, hφ, hφ, map_pow] at this
    exact this
  exact ⟨w798851 _ w145499, w798851 _ w632446⟩

end w439130.w705092.w151119.w438592.w868406.w863937
