module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w878502

theorem v509250 (f : w260135) :
    (algebraMap w260135 E).comp (aeval (R := ℚ) f).toRingHom = (aeval (ι f)).toRingHom := by
  refine Polynomial.ringHom_ext (fun a => ?_) (by simp [ι])
  exact RingHom.congr_fun (Subsingleton.elim
    (((algebraMap w260135 E).comp (aeval (R := ℚ) f).toRingHom).comp C)
    ((aeval (ι f)).toRingHom.comp C)) a

theorem w899174 (f : w260135) (q : ℚ[X]) : ι (aeval f q) = aeval (ι f) q :=
  RingHom.congr_fun (v509250 f) q

theorem w577327 {f g R : w260135} (h : R.eval₂ (aeval f).toRingHom g = 0) (z : ℚ × ℚ) :
    R.evalEval (ev f z) (ev g z) = 0 := by
  have key := congrArg (evalEvalRingHom z.1 z.2) h
  rw [hom_eval₂, map_zero] at key
  have hc : (evalEvalRingHom z.1 z.2).comp (aeval f).toRingHom = evalRingHom (ev f z) := by
    ext a
    · simp
    · simp [ev]
  rw [hc, eval₂_evalRingHom] at key
  exact key

theorem w340079 {f : w260135} {c : E} (hc : c ∈ ℚ⟮ι f⟯) :
    ∃ a b : ℚ[X], aeval (ι f) b ≠ 0 ∧ c = aeval (ι f) a / aeval (ι f) b := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hc
  by_cases hs : aeval (ι f) s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, rfl⟩

theorem w153105 {f : w260135} {z : E} (hz : IsAlgebraic ℚ⟮ι f⟯ z) :
    ∃ p : ℚ[X], aeval (ι f) p ≠ 0 ∧ ∃ M : w260135, M.Monic ∧
      M.eval₂ (aeval (ι f)).toRingHom (aeval (ι f) p * z) = 0 := by
  classical
  set φ : ℚ[X] →+* E := (aeval (ι f)).toRingHom
  set Q := (minpoly ℚ⟮ι f⟯ z).map (algebraMap ℚ⟮ι f⟯ E) with w880091
  have hQ : Q.Monic := (minpoly.monic hz.isIntegral).map _
  have hQz : Q.eval₂ (RingHom.id E) z = 0 := by
    rw [w880091, eval₂_map, RingHom.id_comp]
    exact minpoly.aeval _ _
  have hmem (i : ℕ) : Q.coeff i ∈ ℚ⟮ι f⟯ := by
    rw [w880091, coeff_map]
    exact SetLike.coe_mem _
  choose a b hb hab using fun i => w340079 (hmem i)
  set n := Q.natDegree
  set p := ∏ i ∈ Finset.range n, b i
  have hp : φ p ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  have w800715 (i : ℕ) (hi : i < n) :
      Q.coeff i * φ p = φ (a i * ∏ j ∈ (Finset.range n).erase i, b j) := by
    change _ * φ (∏ i ∈ Finset.range n, b i) = _
    rw [hab i, ← Finset.mul_prod_erase (Finset.range n) b (Finset.mem_range.2 hi)]
    simp only [map_mul, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hb i]
  have hlifts : scaleRoots Q (φ p) ∈ lifts φ := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots]
    rcases lt_or_ge k n with hk | hk
    · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      rw [hm, pow_succ', ← mul_assoc, w800715 k hk, ← map_pow, ← map_mul]
      exact Set.mem_range_self _
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases hk.eq_or_lt with rfl | hk
      · rw [hQ.coeff_natDegree]
        exact ⟨1, map_one φ⟩
      · rw [coeff_eq_zero_of_natDegree_lt hk]
        exact ⟨0, map_zero φ⟩
  obtain ⟨M, w083861, -, hM⟩ := lifts_and_natDegree_eq_and_monic hlifts ((monic_scaleRoots_iff _).2 hQ)
  refine ⟨p, hp, M, hM, ?_⟩
  rw [← eval_map, w083861]
  exact scaleRoots_eval₂_eq_zero (RingHom.id E) hQz

theorem w913582 {f M : w260135} {w : E} (hM : M.Monic) (hw : M.eval₂ (aeval (ι f)).toRingHom w = 0) :
    ∃ g : w260135, ι g = w ∧ M.eval₂ (aeval f).toRingHom g = 0 := by
  have hφ := (v509250 f).symm
  have hint : IsIntegral w260135 w :=
    ⟨M.map (aeval (R := ℚ) f).toRingHom, hM.map _, by rw [eval₂_map, ← hφ]; exact hw⟩
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨g, hg, IsFractionRing.injective w260135 E ?_⟩
  rw [hom_eval₂, ← hφ, map_zero, hg]
  exact hw

theorem w330862 (w051453 : w018149) {f g : w260135} (hf : Function.Surjective (ev f))
    (h : ∃ M : w260135, M.Monic ∧ M.eval₂ (aeval f).toRingHom g = 0) : ∃ q : ℚ[X], g = aeval f q := by
  classical
  have hex : ∃ d, ∃ M : w260135, M.Monic ∧ M.eval₂ (aeval f).toRingHom g = 0 ∧ M.natDegree = d :=
    let ⟨M, h1, h2⟩ := h
    ⟨_, M, h1, h2, rfl⟩
  obtain ⟨R, hR, w221876, w795580⟩ := Nat.find_spec hex
  have w432456 : ∃ q : ℚ[X], R.eval q = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨s, hs⟩ := (w051453 R hR hno).nonempty
    obtain ⟨z, rfl⟩ := hf s
    exact hs (ev g z) (w577327 w221876 z)
  obtain ⟨q, hq⟩ := w432456
  have hfac : (X - C q) * (R /ₘ (X - C q)) = R := mul_divByMonic_eq_iff_isRoot.2 hq
  have hR' : (R /ₘ (X - C q)).Monic := (monic_X_sub_C q).of_mul_monic_left (by rw [hfac]; exact hR)
  have w237745 : (R /ₘ (X - C q)).natDegree < R.natDegree := by
    conv_rhs => rw [← hfac]
    rw [(monic_X_sub_C q).natDegree_mul hR', natDegree_X_sub_C]
    omega
  rw [← hfac, eval₂_mul] at w221876
  rcases mul_eq_zero.1 w221876 with h1 | h1
  · refine ⟨q, sub_eq_zero.1 ?_⟩
    simpa using h1
  · exact absurd ⟨_, hR', h1, rfl⟩ (Nat.find_min hex (w795580 ▸ w237745))

end w878502

theorem w172972 : w878502 := by
  intro w051453 f hf z hz
  obtain ⟨p, hp, M, hM, w646646⟩ := w878502.w153105 hz
  obtain ⟨g, hg, hMg⟩ := w878502.w913582 hM w646646
  obtain ⟨q, rfl⟩ := w878502.w330862 w051453 hf ⟨M, hM, hMg⟩
  rw [mem_adjoin_simple_iff]
  refine ⟨q, p, ?_⟩
  rw [eq_div_iff hp, mul_comm, ← hg]
  exact w878502.w899174 f q

end w439130.v648205.w308999
