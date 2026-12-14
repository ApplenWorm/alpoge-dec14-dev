import P.M87860
import P.M79863

open w403962.w732699
namespace w595962.w325710

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem w328053 (φ : R →+* S) (ζ : R) (y : v892385 (Fin g) M → R) :
    φ (v493246 ζ y l u) = v493246 (φ ζ) (φ ∘ y) l u := by
  simp only [v493246, map_sum, map_mul, map_pow, Function.comp_apply]

theorem w924032 (ζ c : R) (y : v892385 (Fin g) M → R) :
    v493246 ζ (c • y) l u = c * v493246 ζ y l u := by
  simp only [v493246, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem w113756 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω) :
    v493246 (w244397 (1 / M ^ 2)) (w071700 M Ω) l u = w360844 1 (v422919 M u) (w498431 Ω)
      (v422919 M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := w158364 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show w881019 (0 : v892385 (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : v422919 M l + v422919 M u = w680086 r + w099752 q := by
    rw [v422919, v422919, ← smul_add, ← w340534, hq, w340534,
      w896139, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← w881204]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : v892385 (Fin g) M => v341837 M (l + u) (w881019 r')) =
    {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : w244397 (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = w244397 (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← w262027,
      Int.emod_def]
    refine w205253 (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [v493246, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [w360844, e, w510129 h, ← w667545, ← w928827,
    ← mul_assoc, ← w928827, w071700]
  congr 2
  rw [w881204 r, v422919, v422919, w478646,
    w844390, w844390, w699023,
    w699023,
    dotProduct_comm q.1 (w881019 r).2, dotProduct_comm q.2 (w881019 r).1]
  push_cast
  field_simp
  ring

end w595962.w325710
