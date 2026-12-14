import P.M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w280584

variable {R : Type} [CommRing R]

def w649148 (R : Type) [CommRing R] : Subalgebra R R⸨X⸩ where
  toSubsemiring := (HahnSeries.ofPowerSeries ℤ R).rangeS
  algebraMap_mem' r := ⟨PowerSeries.C r, by
    rw [w541206.w752861, HahnSeries.ofPowerSeries_C]; rfl⟩

theorem w467739 {y : R⸨X⸩} : y ∈ w649148 R ↔ ∀ n < 0, y.coeff n = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ n hn
    simp [PowerSeries.coeff_coe, hn]
  · intro hy
    refine ⟨PowerSeries.mk fun m => y.coeff m, ?_⟩
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact (hy n h).symm
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega

private lemma w042344 (p : PowerSeries R) : ((p : PowerSeries R) : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff p := by
  simp [PowerSeries.coeff_coe]

private lemma w321198 {y : R⸨X⸩} (hy : y ∈ w649148 R) : ∃ p : PowerSeries R, (p : R⸨X⸩) = y := hy

theorem w258411 {x y : R⸨X⸩} (hx : x ∈ w649148 R) (hy : y ∈ w649148 R) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨p, rfl⟩ := w321198 hx
  obtain ⟨q, rfl⟩ := w321198 hy
  rw [← PowerSeries.coe_mul, w042344, w042344, w042344, map_mul]

private lemma v607540 {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    aeval (fun i => ((p i : PowerSeries R) : R⸨X⸩)) P = ((aeval p P : PowerSeries R) : R⸨X⸩) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

private lemma w962028 {σ : Type} {v : σ → R⸨X⸩} (w573381 : ∀ i, v i ∈ w649148 R) :
    ∃ p : σ → PowerSeries R, (fun i => ((p i : PowerSeries R) : R⸨X⸩)) = v := by
  choose p hp using fun i => w321198 (w573381 i)
  exact ⟨p, funext hp⟩

theorem w853576 {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (w573381 : ∀ i, v i ∈ w649148 R) : aeval v P ∈ w649148 R := by
  obtain ⟨p, rfl⟩ := w962028 w573381
  rw [v607540]
  exact ⟨_, rfl⟩

theorem w470548 {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (w573381 : ∀ i, v i ∈ w649148 R) : (aeval v P).coeff 0 = eval (fun i => (v i).coeff 0) P := by
  obtain ⟨p, rfl⟩ := w962028 w573381
  simp only [v607540, w042344]
  rw [aeval_def, MvPolynomial.eval₂_comp_left, eval]
  have h : PowerSeries.constantCoeff.comp (algebraMap R (PowerSeries R)) = RingHom.id R :=
    RingHom.ext fun r => by simp
  rw [h]
  rfl

theorem w152750 {y : R⸨X⸩} (hy : y ∈ w649148 R)
    (h : IsUnit (y.coeff 0)) : ∃ z ∈ w649148 R, y * z = 1 := by
  obtain ⟨p, rfl⟩ := w321198 hy
  rw [w042344] at h
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr h
  refine ⟨((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), ⟨_, rfl⟩, ?_⟩
  rw [← PowerSeries.coe_mul, ← hu, Units.mul_inv, map_one]

end w439130.w705092.w151119.w280584
