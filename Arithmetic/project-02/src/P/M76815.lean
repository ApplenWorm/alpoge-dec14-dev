import P.M83199

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.w868406.w099902

theorem w142036 {E : Type} [Field E] (z : E⸨X⸩) (hz : ∀ n < 0, z.coeff n = 0) :
    ∃ p : PowerSeries E, (HahnSeries.ofPowerSeries ℤ E p) = z := by
  refine ⟨PowerSeries.mk fun n => z.coeff n, ?_⟩
  ext n
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · exact (hz n h).symm
  · rw [PowerSeries.coeff_mk]
    congr 1
    omega

theorem w151410 {R : Type} [CommRing R] (p : PowerSeries R) :
    LaurentSeries.derivative R (HahnSeries.ofPowerSeries ℤ R p) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative (R := R) p) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  change Ring.choose (n + 1) 1 • ((p : PowerSeries R) : R⸨X⸩).coeff (n + 1) =
    ((PowerSeries.derivative (R := R) p : PowerSeries R) : R⸨X⸩).coeff n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, Ring.choose_one_right]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · obtain rfl : n = -1 := by omega
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.natAbs, by omega⟩
    rw [PowerSeries.coeff_derivative]
    have h3 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [h3, Int.natAbs_natCast, zsmul_eq_mul]
    push_cast
    ring

theorem v754637 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : PowerSeries R) :
    PowerSeries.derivative (R := S) (PowerSeries.map f p) =
      PowerSeries.map f (PowerSeries.derivative (R := R) p) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

theorem w638212 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (D : Derivation R S S)
    (a : S) (Y : Fin 3 → S) :
    ((fun k => a * Y k) ⨯₃ fun k => D (a * Y k)) = a ^ 2 • (Y ⨯₃ fun k => D (Y k)) := by
  funext k
  fin_cases k <;> simp [cross_apply, Derivation.leibniz] <;> ring

theorem w521468 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (u v : Fin 3 → R) :
    (fun k => φ ((u ⨯₃ v) k)) = (φ ∘ u) ⨯₃ (φ ∘ v) := by
  funext k
  fin_cases k <;> simp [cross_apply]

end w439130.w705092.w151119.w438592.w868406.w099902
