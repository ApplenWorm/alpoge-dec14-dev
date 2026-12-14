module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w885106 {R : Type*} [CommRing R] {h x : MvPolynomial (Fin 2) R} (m : ℕ)
    (hx : h ^ (m + 1) ∣ x) : h ^ m ∣ pderiv 0 x := by
  obtain ⟨e, rfl⟩ := hx
  have : pderiv 0 (h ^ (m + 1) * e) = h ^ m * (h * pderiv 0 e + ((m : MvPolynomial (Fin 2) R) + 1) * pderiv 0 h * e) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  rw [this]
  exact dvd_mul_right _ _

theorem w779845 (w431653 : w732475) : w952228 := by
  intro p _ a b r h om Q hG hI
  obtain ⟨s, w, n, c, hs, w800729, hc, hQ⟩ := hI
  obtain ⟨u, v, g, w', -, -, -, hom⟩ := hG
  haveI : DecompositionMonoid (w669257 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (w669257 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (w669257 p); exact inferInstance)
  have hL : ∀ f g : w101355 p, w908460 p b (f * g) = w908460 p b f * g + f * w908460 p b g :=
    fun f g => (w431653 p a b 0 f g).2.2.1
  let w697783 : w101355 p →+ w101355 p := AddMonoidHom.mk' (w908460 p b) (fun f g => (w431653 p a b 0 f g).2.2.2)
  have w415848 : ∀ x : w669257 p, w908460 p b (Polynomial.C x) = Polynomial.C (pderiv 0 x) := by
    intro x
    simp [w908460, Polynomial.sum_C_index, Polynomial.monomial_zero_left]
  have hN1 : w908460 p b 1 = 0 := by simpa using w415848 1
  have w646132 : ∀ j : ℕ, w908460 p b (om ^ (j + 1)) = ((j : w101355 p) + 1) * om ^ j * w908460 p b om := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hL, ih]
      push_cast
      ring
  set c0 : ℕ → w669257 p := fun j => if j ≤ n then c j else 0 with w312233
  have w621878 : c0 (n + 1) = 0 := by simp [w312233]
  have hc0 : ∀ j, h ^ (r - p * j) ∣ c0 j := by
    intro j
    by_cases hj : j ≤ n
    · simp only [w312233, hj, if_true]; exact hc j
    · simp only [w312233, hj, if_false]; exact dvd_zero _
  have w307765 : Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
    rw [hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [w312233, this, if_true]
  have w401818 : w908460 p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) =
      ∑ j ∈ Finset.range (n + 1), (Polynomial.C (pderiv 0 (c0 j)) * om ^ j +
        Polynomial.C (c0 (j + 1)) * ((j : w101355 p) + 1) * om ^ j * w908460 p b om) := by
    change w697783 _ = _
    rw [map_sum]
    simp only [w697783, AddMonoidHom.mk'_apply, hL, w415848]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, hN1, w621878]
    simp only [mul_zero, add_zero, map_zero, zero_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [w646132]; ring
  refine ⟨s * s, w + w, n, fun j => s * pderiv 0 (c0 j) - pderiv 0 s * c0 j +
    s * (((j : w669257 p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)), hs.mul hs, w800729.mul_left w800729, ?_, ?_⟩
  · intro j
    refine dvd_add (dvd_sub (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left
      (dvd_trans (pow_dvd_pow h (by omega)) (hc0 j)) _)) ?_
    · by_cases hm : r - p * j = 0
      · rw [show r - 1 - p * j = 0 by omega, pow_zero]; exact one_dvd _
      · apply w885106
        rw [show r - 1 - p * j + 1 = r - p * j by omega]
        exact hc0 j
    · have hd : h ^ (r - 1 - p * j) ∣ c0 (j + 1) * h ^ (p - 1) := by
        refine dvd_trans ?_ (mul_dvd_mul_right (hc0 (j + 1)) _)
        rw [← pow_add]
        apply pow_dvd_pow
        rw [mul_add, mul_one]
        generalize p * j = q
        omega
      have e : s * (((j : w669257 p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)) =
          (s * ((j : w669257 p) + 1) * g) * (c0 (j + 1) * h ^ (p - 1)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hd _
  · calc Polynomial.C (s * s) * w908460 p b Q
        = Polynomial.C s * w908460 p b (Polynomial.C s * Q) -
            Polynomial.C (pderiv 0 s) * (Polynomial.C s * Q) := by
          rw [hL, w415848, map_mul]; ring
      _ = Polynomial.C s * w908460 p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) -
            Polynomial.C (pderiv 0 s) * ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
          rw [w307765]
      _ = _ := by
          rw [w401818, hom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one]
          ring

end w439130.v447140.w851393
