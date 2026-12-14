module
public import P.M64649

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

private theorem w156202 (hF : w513139) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : w266749 W L) {z w : ℂ} (h : z - w ∈ L.lattice) :
    w778996 W L z = w778996 W L w := by
  have hzw := w078145 hF hL w (z - w)
  rwa [show w + (z - w) = z by ring, (w827381 hF hL _).2 h, add_zero] at hzw

theorem w570929 (hF : w513139) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite := by
  refine (Set.finite_range fun w085426 : Fin n × Fin n =>
    w778996 W L (((w085426.1 : ℕ) : ℂ) * L.ω₁ / n + ((w085426.2 : ℕ) : ℂ) * L.ω₂ / n)).subset ?_
  intro P hP
  obtain ⟨z, rfl⟩ := w803032 hF hL P
  have hnz : (n : ℂ) * z ∈ L.lattice := by
    rw [← w827381 hF hL, ← nsmul_eq_mul]
    have w428092 := map_nsmul (w691310 hF hL) n z
    exact w428092.trans hP
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hnz
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have w929843 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 := Int.emod_nonneg a hn'
  have w055743 := Int.emod_nonneg b hn'
  have w350689 := Int.emod_lt_of_pos a (by exact_mod_cast hn : (0 : ℤ) < n)
  have hb1 := Int.emod_lt_of_pos b (by exact_mod_cast hn : (0 : ℤ) < n)
  refine ⟨(⟨(a % n).toNat, by omega⟩, ⟨(b % n).toNat, by omega⟩), ?_⟩
  apply w156202 hF hL
  rw [PeriodPair.mem_lattice]
  refine ⟨-(a / n), -(b / n), ?_⟩
  have ha : (a : ℂ) = n * ((a / n : ℤ) : ℂ) + ((a % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv a n)
    push_cast at h
    linear_combination -h
  have hb : (b : ℂ) = n * ((b / n : ℤ) : ℂ) + ((b % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv b n)
    push_cast at h
    linear_combination -h
  have hca : (((a % n).toNat : ℕ) : ℂ) = ((a % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0]
  have hcb : (((b % n).toNat : ℕ) : ℂ) = ((b % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg w055743]
  simp only [hca, hcb]
  push_cast
  rw [ha, hb] at hab
  field_simp
  linear_combination -hab

end w387988
