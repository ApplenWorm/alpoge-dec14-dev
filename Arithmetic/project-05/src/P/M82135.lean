module

public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial

namespace v748001

theorem w991419 (G : w260135) (n : ℕ) : (v608009 G).coeff n = derivative (G.coeff n) := by
  simp only [v608009, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem w799744 (p q : w260135) : v608009 (p * q) = v608009 p * q + p * v608009 q := by
  ext1 n
  simp only [w991419, coeff_mul, coeff_add, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem w522243 {G h : w260135} (hs : v374654 G) (hd : h * h ∣ G) : IsUnit h := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨p, q, r, e⟩ := hs
  refine isUnit_of_dvd_one ?_
  rw [← e]
  have h₁ : h ∣ v608009 (h * h * k) := by
    rw [mul_assoc, w799744, w799744]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have h₂ : h ∣ derivative (h * h * k) := by
    rw [mul_assoc, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

theorem w885963 (f : w260135) (c : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    (f - C (C c)).Monic ∧ (f - C (C c)).natDegree = f.natDegree := by
  refine ⟨hm.sub_of_left ?_, natDegree_sub_C⟩
  refine (degree_C_le).trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hd

theorem w503563 (f : w260135) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) (hab : a ≠ b)
    (hs : v374654 (f - C (C a))) (v : E) : v ^ 3 ≠ ι (f - C (C a)) / ι (f - C (C b)) := by
  intro w573381
  obtain ⟨ha, hda⟩ := w885963 f a hm hd
  obtain ⟨hb, -⟩ := w885963 f b hm hd
  set w950745 := f - C (C a)
  set w929335 := f - C (C b)
  have w292498 : w950745 ≠ 0 := ha.ne_zero
  have w075897 : w929335 ≠ 0 := hb.ne_zero
  have hua : ¬ IsUnit w950745 := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨h, hi, hh⟩ := WfDvdMonoid.exists_irreducible_factor hua w292498
  have hp : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.1 hi
  have hnb : ¬ h ∣ w929335 := fun hb' => by
    have hc : h ∣ C (C (b - a)) := by
      have := dvd_sub hh hb'
      simpa [w950745, w929335, map_sub] using this
    exact hi.not_isUnit (isUnit_of_dvd_unit hc
      (isUnit_C.2 (isUnit_C.2 (sub_ne_zero.2 hab.symm).isUnit)))
  have hsq : ¬ h ^ 2 ∣ w950745 := fun h2 =>
    hi.not_isUnit (w522243 hs (by simpa [sq] using h2))
  obtain ⟨m, n, hn, rfl⟩ := IsFractionRing.div_surjective (A := w260135) v
  have w143865 : n ≠ 0 := nonZeroDivisors.ne_zero hn
  have w988811 : ι n ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).2 w143865
  have w451495 : ι w929335 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).2 w075897
  have key : m ^ 3 * w929335 = w950745 * n ^ 3 := by
    apply IsFractionRing.injective w260135 E
    have e : (algebraMap w260135 E m / algebraMap w260135 E n) ^ 3 * ι w929335 = ι w950745 := by
      rw [w573381, div_mul_cancel₀ _ w451495]
    simp only [ι] at e w988811
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ w988811)] at e
    simpa [map_mul, map_pow] using e
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [w292498, w143865] at key
  have e := congrArg (emultiplicity h) key
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp,
    emultiplicity_eq_zero.2 hnb, (emultiplicity_eq_coe (n := 1)).2 ⟨by simpa using hh, hsq⟩,
    (FiniteMultiplicity.of_prime_left hp hm0).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hp w143865).emultiplicity_eq_multiplicity] at e
  rw [add_zero, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_inj] at e
  omega

end v748001
end w439130.v648205.w308999
