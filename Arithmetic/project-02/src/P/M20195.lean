import P.M24923
import P.M69025

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w303889
open w541206 w742786

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {D : ℂ[X]}

private theorem w873363 {y : ℂ⸨X⸩} (hk : 0 < k) (hy : w371391 k y) :
    w107538 y ≠ 0 ∧ (w107538 y).order = -((k : ℤ) + 1) := by
  have hc : ∀ j : ℤ, (w107538 y).coeff j = (j + 1) • y.coeff (j + 1) := fun j => by
    simp [w107538, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  have h1 : (w107538 y).coeff (-((k : ℤ) + 1)) ≠ 0 := by
    rw [hc, show -((k : ℤ) + 1) + 1 = -k by ring, hy.1]
    simpa using hk.ne'
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1,
    w288743 (fun j hj => by rw [hc, hy.2 _ (by omega), smul_zero]) h1⟩

private theorem w480081 {y : ℂ⸨X⸩} (hk : 0 < k) (hy : w371391 k y) (hD : D ≠ 0) :
    aeval y D ≠ 0 ∧ (aeval y D).order = -((D.natDegree * k : ℕ) : ℤ) := by
  have w573381 : ∀ i ∈ Finset.range (D.natDegree + 1), w371391 (i * k) (y ^ i) := fun i _ => hy.pow i
  have hlt : ∀ i ∈ Finset.range (D.natDegree + 1), D.natDegree * k < i * k → D.coeff i = 0 := fun i _ hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_mul_lt_mul_right hi k.zero_le)
  have h1 : (aeval y D).coeff (-((D.natDegree * k : ℕ) : ℤ)) ≠ 0 := by
    rw [w159441 y D.natDegree.lt_succ_self, w120104 (w := fun i => i * k)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hk hij) w573381 (Finset.self_mem_range_succ _) hlt]
    exact mt leadingCoeff_eq_zero.1 hD
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, w288743 ?_ h1⟩
  rw [w159441 y D.natDegree.lt_succ_self]
  exact w597211 (w := fun i => i * k) w573381 fun i hi h => hlt i hi (by exact_mod_cast h)

theorem w710721.v500185 {ω : ℂ⸨X⸩} (h : w710721 φ 0 D ω) (hk : 0 < k) (hφ : w371391 k φ.1) : ω = 0 := by
  have h2 := h.2
  rw [w219833, ZeroMemClass.coe_zero, zero_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (w480081 hk hφ h.1).1

theorem w710721.w376664 {ω : ℂ⸨X⸩} (h : w710721 φ a D ω) (hk : 0 < k) (hφ : w371391 k φ.1) (ha : a ≠ 0) {n : ℕ}
    (hn : a.1.order = -n) : (∀ j < 0, ω.coeff j = 0) ↔ n + k < k * D.natDegree := by
  have h2 := h.2
  rw [w219833] at h2
  obtain ⟨hd, hd'⟩ := w873363 hk hφ
  obtain ⟨he, w681963⟩ := w480081 hk hφ h.1
  have ha' : a.1 ≠ 0 := fun e => ha (Subtype.ext e)
  have hω : ω ≠ 0 := fun e => mul_ne_zero ha' hd (by rw [h2, e, mul_zero])
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul ha' hd, HahnSeries.order_mul he hω, hn, hd', w681963] at ho
  rw [← HahnSeries.le_order_iff_forall hω, mul_comm k]
  omega

end w439130.w705092.w303889
