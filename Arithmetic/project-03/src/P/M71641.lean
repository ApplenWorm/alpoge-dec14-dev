import P.M48759

namespace v790910.w600746

open NumberField w217432
variable {K : w870640} [NumberField K]

theorem w818619 {c : w340002} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : w793557 K | ∃ E : v200799 w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 w340002, (x : w340002) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := w141057 (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.w093269, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff, ← w711555.w268076,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 w340002) w340002), ← eq_intCast (algebraMap ℤ (𝓞 w340002)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE (w711555.w265827 E.e d)

theorem w406786 (z : w340002) : {w : w793557 K | ∃ g, w827422 w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : w340002 | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite w340002).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    w818619 (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : w340002 →+* w340002).toIntAlgHom, ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (w711555.w951591 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : w340002 →+* w340002).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem w613759 {N : Subgroup (v419327 K)} (ho : w876925 N) :
    {w : w793557 K | ∃ g, w827422 w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => w406786 (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end v790910.w600746
