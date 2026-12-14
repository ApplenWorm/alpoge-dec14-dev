module
public import P.M28414

@[expose] public section

namespace w439130.w859866

theorem w009767 : w486372 := by
  intro d Y Z hY w948063 w512847
  have w579870 : d ≠ 0 := by omega
  have hex : ∃ e, e ∣ d ∧ Y < e := ⟨d, dvd_refl d, w948063⟩
  classical
  set e := Nat.find hex with he
  obtain ⟨hed, w356727⟩ := Nat.find_spec hex
  rw [← he] at hed w356727
  refine ⟨e, hed, w356727, ?_⟩
  have he1 : e ≠ 1 := by omega
  set p := e.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime he1
  have hpe : p ∣ e := Nat.minFac_dvd e
  have w903077 : p ≤ Z :=
    w512847 p (Nat.mem_primeFactors.2 ⟨hpp, hpe.trans hed, w579870⟩)
  have w146431 : e / p ∣ d := (Nat.div_dvd_of_dvd hpe).trans hed
  have w883363 : e / p < e := Nat.div_lt_self (by omega) hpp.one_lt
  have w715305 : e / p ≤ Y := by
    by_contra h
    exact Nat.find_min hex (he ▸ w883363) ⟨w146431, by omega⟩
  calc e = e / p * p := (Nat.div_mul_cancel hpe).symm
    _ ≤ Y * Z := Nat.mul_le_mul w715305 w903077

end w439130.w859866
