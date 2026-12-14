module

public import P.M73293

@[expose] public section

namespace w387988

open Polynomial

private theorem w479393 {g : ℤ[X]} (hg : g.Monic) (w795580 : 0 < g.natDegree)
    {d k : ℤ} (h₁ : d ∣ g.eval k) (h₂ : d ∣ g.derivative.eval k) : d ∣ g.discr := by
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl
    (natDegree_derivative_le g) (Or.inl w795580.ne')
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp w795580)
  have w000881 := congrArg (eval k) hab
  simp only [eval_add, eval_mul, eval_C] at w000881
  have hd : d ∣ resultant g g.derivative g.natDegree (g.natDegree - 1) :=
    w000881 ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  rw [hres, hg.leadingCoeff, mul_one] at hd
  exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hd

theorem w428087 : w723470 := by
  intro r f g k y hg w795580 _ hfr hgf hfg hfy w029106 p hp hpg w105227
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have w678886 : ¬ (p : ℤ) ∣ g.derivative.eval k := fun h =>
    w105227 (w479393 hg (by omega) hpg h)
  obtain ⟨φ, w905221, w834384⟩ :
      ∃ φ ∈ UniqueFactorizationMonoid.factors g, (p : ℤ) ∣ φ.eval k := by
    have h := eval_dvd (x := k) (UniqueFactorizationMonoid.factors_prod hg.ne_zero).symm.dvd
    rw [eval_multiset_prod] at h
    obtain ⟨a, ha, hpa⟩ := hp'.exists_mem_multiset_dvd (hpg.trans h)
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨φ, hφ, hpa⟩
  have w349505 := UniqueFactorizationMonoid.irreducible_of_factor φ w905221
  obtain ⟨ψ, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors w905221
  have w171116 : ¬ (p : ℤ) ∣ ψ.eval k := fun h => w678886 <| by
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left w834384 _)
  have hφψ : IsRelPrime φ ψ :=
    w349505.isRelPrime_iff_not_dvd.mpr fun h => w171116 (w834384.trans (eval_dvd h))
  have w260546 : f ≠ 0 := by rintro rfl; simp at w029106
  obtain ⟨u, h, w362033, rfl⟩ := WfDvdMonoid.max_power_factor w260546 w349505
  have w586464 : h ∣ ψ ^ r := by
    rw [mul_pow] at hfg
    exact ((w349505.isRelPrime_iff_not_dvd.mpr w362033).symm.pow_right).dvd_of_dvd_mul_left
      ((dvd_mul_left h _).trans hfg)
  have w555506 : ψ ∣ h := (hφψ.symm.pow_right (n := u)).dvd_of_dvd_mul_left
    ((dvd_mul_left ψ φ).trans hgf)
  have w767044 : h ≠ 0 := by rintro rfl; simp at w029106
  have w018247 : φ ≠ 0 := w349505.ne_zero
  have w774950 : ψ ≠ 0 := by rintro rfl; simp at w795580
  have w153527 : 0 < φ.natDegree := by
    by_contra! h0
    have hlc := hg.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff, Nat.le_zero.mp h0] at hlc
    exact w349505.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), isUnit_C]
      exact .of_mul_eq_one _ hlc)
  have hu : 1 ≤ u := by
    by_contra! hu0
    obtain rfl : u = 0 := by omega
    exact w362033 (by simpa using (dvd_mul_right φ ψ).trans hgf)
  have w152758 := natDegree_le_of_dvd w555506 w767044
  rw [natDegree_mul w018247 w774950] at w795580
  rw [natDegree_mul (pow_ne_zero _ w018247) w767044, natDegree_pow] at hfr
  have w860678 : u < r := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_mul]
  refine dvd_mul_of_dvd_left ?_ _
  by_contra hp2
  rw [eval_mul, eval_pow] at w029106 hfy
  have w157691 : φ.eval k ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : u ≠ 0)] at w029106
  have hhk : h.eval k ≠ 0 := right_ne_zero_of_mul w029106
  have hy : y ≠ 0 := ne_zero_pow (by omega) (hfy ▸ w029106)
  have w573381 : padicValInt p (φ.eval k) = 1 := by
    have h1 := (padicValInt_dvd_iff 1 _).mp (by simpa using w834384)
    have h2 := mt (padicValInt_dvd_iff 2 _).mpr hp2
    omega
  have w735866 : padicValInt p (h.eval k) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hd => w171116 (hp'.dvd_of_dvd_pow (hd.trans (by
      simpa using eval_dvd (x := k) w586464)))
  have w462571 (a : ℤ) (n : ℕ) : padicValInt p (a ^ n) = n * padicValInt p a := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  have w107972 := congrArg (padicValInt p) hfy
  rw [padicValInt.mul (pow_ne_zero _ w157691) hhk, w462571, w462571, w573381, w735866] at w107972
  obtain h0 | h0 := (padicValInt p y).eq_zero_or_pos
  · rw [h0, mul_zero] at w107972
    omega
  · nlinarith

end w387988
