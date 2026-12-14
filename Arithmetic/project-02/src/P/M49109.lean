import P.M24923
import P.M10030

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w303889
open w541206 w742786
open w772194 (v506607)

variable {P R : Type} [CommRing R] {g : ℕ} {ρ : P → R →+* ℂ} {C : w569116 R g}

theorem w896836 (cl : w325526) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.v225906) {y : R⸨X⸩}
    (hy : ∀ p, y.map (ρ p) ∈ (C.map (ρ p)).ring) : y ∈ C.ring := by
  obtain ⟨m, hm⟩ := w529827 y
  have h : y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
    ext n
    refine sub_eq_zero.1 (hρ _ fun p => ?_)
    have h := (cl g ℂ _ ((cl g R C hC).2.2.2.2 ℂ (ρ p)).1).2.1 _ (hy p) m (hm.map (ρ p))
    have h' : v878620 (ρ p) y = v878620 (ρ p) (∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) := by
      simp only [map_sum, w244130]
      exact h
    rw [map_sub, sub_eq_zero]
    exact congrArg (HahnSeries.coeff · n) h'
  rw [h]
  exact C.ring.sum_mem fun j _ => v944768 _ (w084280 C j)

theorem w819160 (C : w569116 R g) (i : Fin g) : ∃ η : R⸨X⸩, ∀ ρ : R →+* ℂ, v878620 ρ η = v066965 (C.map ρ) i := by
  refine ⟨HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => (if n + 1 = Nat.nth (· ∈ C.w658876) i then 1 else 0) -
    (C.f (n + 1)).coeff (-(Nat.nth (· ∈ C.w658876) i : ℕ))), fun ρ => ?_⟩
  ext n
  simp only [v435909, HahnSeries.map_coeff, v066965, PowerSeries.coeff_coe, apply_ite ρ, map_zero, map_one,
    PowerSeries.coeff_mk, map_sub]
  rfl

theorem w371490 (ρ : R →+* ℂ) (n : ℤ) (c : R) : v878620 ρ (HahnSeries.single n c) = HahnSeries.single n (ρ c) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · simp [v435909]
  · simp [v435909, h]

theorem w296703 (cl : w325526) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.v225906) {k : ℕ}
    (hk : IsUnit (k : R)) (D : R[X]) (i : Fin g) (φ a : ∀ p, (C.map (ρ p)).ring)
    (hφ : ∀ p, (φ p).1 = HahnSeries.single (-(k : ℤ)) 1)
    (ha : ∀ p, w710721 (φ p) (a p) (D.map (ρ p)) (v066965 (C.map (ρ p)) i)) :
    ∃ a₀ ∈ C.ring, ∀ p, (a p).1 = a₀.map (ρ p) := by
  obtain ⟨η, hη⟩ := w819160 C i
  obtain ⟨c, hc⟩ := hk.exists_right_inv
  have h : ∀ p, (a p).1 = v878620 (ρ p)
      (aeval (HahnSeries.single (-(k : ℤ)) 1 : R⸨X⸩) D * η * HahnSeries.single (k + 1 : ℤ) (-c)) := fun p => by
    have hc' : (k : ℂ) * ρ p c = 1 := by rw [← map_natCast (ρ p), ← map_mul, hc, map_one]
    have hd : w107538 (φ p).1 * HahnSeries.single (k + 1 : ℤ) (ρ p (-c)) = 1 := by
      rw [hφ, w107538, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, HahnSeries.single_mul_single]
      simp [hc']
    rw [map_mul, map_mul, w685284, w371490, w371490, map_one, hη, ← hφ p, ← w219833, ← (ha p).2,
      mul_assoc, hd, mul_one]
  exact ⟨_, w896836 cl hρ hC fun p => (h p).subst (a p).2, h⟩

end w439130.w705092.w303889
