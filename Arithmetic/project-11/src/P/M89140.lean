import P.M77875

section

noncomputable section
namespace w403962.w759676
open Polynomial
variable {s : ℕ}

private theorem w538349 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N :=
  calc (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ u ^ N := by gcongr

private theorem w268010 {y a : w384117 s} (hy : IsIntegral (w222586 s) y)
    (ha : aeval a (minpoly (w222586 s) y) = 0) :
    ∃ φ : w384117 s ≃ₐ[w932981 s] w384117 s, φ y = a := by
  refine minpoly.exists_algEquiv_of_root' hy.tower_top.isAlgebraic ?_
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' (w932981 s) hy, aeval_map_algebraMap]

private theorem w796328 (y : w658516 s) :
    ∃ Z : Multiset (w658516 s), (minpoly (w222586 s) y).map v671116 = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (w222586 s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : w384117 s ≃ₐ[w932981 s] w384117 s, φ (y : w384117 s) = (z : w384117 s) := by
  have w567796 : IsIntegral (w222586 s) (y : w384117 s) := y.2
  have w075690 : minpoly (w222586 s) (y : w384117 s) = minpoly (w222586 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (w222586 s) (y : w384117 s)).Monic := minpoly.monic w567796
  set p := (minpoly (w222586 s) (y : w384117 s)).map (algebraMap (w222586 s) (w384117 s)) with w218842
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have w432456 : ∀ a ∈ p.roots, aeval a (minpoly (w222586 s) (y : w384117 s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, w218842, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (w222586 s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact w432456 a ha⟩
  refine ⟨p.roots.attach.map fun a => ⟨a.1, hint a.1 a.2⟩, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (w658516 s) (w384117 s)) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← w075690, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqm.map _) hcard, ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  · rw [Multiset.card_map, Multiset.card_attach, hcard, w218842, hqm.natDegree_map, w075690]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 hz
    exact w268010 w567796 (w432456 a ha)

end w403962.w759676

open Polynomial IntermediateField w403962.w759676 in
theorem w403962.w759676.w658738 : w403962.w759676.w722575 := by
  intro w725101 w678707 w250094 b N s K _ y hy hX hN hH
  obtain ⟨Z, w253622, hZc, w667622⟩ := w796328 y
  set q := minpoly (w222586 s) y with hq
  have w567796 : IsIntegral (w222586 s) (y : w384117 s) := y.2
  have hqm : q.Monic := minpoly.monic (integralClosure.isIntegral y)
  have hF : minpoly (w932981 s) (y : w384117 s) = q.map (algebraMap (w222586 s) (w932981 s)) := by
    rw [hq, ← minpoly.algebraMap_eq Subtype.val_injective y]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (w932981 s) w567796
  have hK : minpoly (w932981 s) (⟨y, hy⟩ : K) = q.map (algebraMap (w222586 s) (w932981 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (w384117 s)).injective ⟨y, hy⟩).symm
  have w275887 : IsIntegral (w932981 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have w795580 : q.natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := w932981 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have w523757 : ∀ z ∈ Z, v489348 w250094 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := w667622 z hz
    have hint : IsIntegral (w222586 s) (φ (y : w384117 s)) := hφ ▸ z.2
    have e : (⟨φ (y : w384117 s), hint⟩ : w658516 s) = z := Subtype.ext hφ
    exact e ▸ (w725101 s w250094 b b y y hX).2.2.2.2.2.2 φ hint hH
  have w428092 : ∀ χ : w658516 s →+* ℂ, (q.map v671116).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [w253622, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp)
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ w250094 * r := fun r hr => by
    have : (2 : ℝ) ≤ w250094 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : w658516 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (v671116 (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((w250094 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact w523757 z hz χ r hr hχ
  have hcoeff : ∀ k, v489348 w250094 (N * b + N) (v671116 (q.coeff k)) := by
    intro k χ r hr hχ
    set P := ((Z.map χ).map fun w => X - C w).prod
    have w513159 : P.natDegree = q.natDegree := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hZc]
    have hu1 : 1 ≤ ((w250094 : ℝ) * r) ^ b := one_le_pow₀ (by linarith [hu r hr])
    have h := coeff_le_of_roots_le (f := RingHom.id ℂ) k (monic_multiset_prod_of_monic _ _
      fun w _ => monic_X_sub_C w) (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
      (by rw [Polynomial.map_id, roots_multiset_prod_X_sub_C]; exact hbound χ r hr hχ)
    rw [Polynomial.map_id, w513159] at h
    rw [← coeff_map, ← coeff_map, w428092]
    calc ‖P.coeff k‖ ≤ (((w250094 : ℝ) * r) ^ b) ^ (q.natDegree - k) * q.natDegree.choose k := h
      _ ≤ (((w250094 : ℝ) * r) ^ b) ^ N * ((w250094 : ℝ) * r) ^ N := by
        refine mul_le_mul (pow_le_pow_right₀ hu1 ((Nat.sub_le _ _).trans w795580)) ?_ (by positivity)
          (by positivity)
        calc (q.natDegree.choose k : ℝ) ≤ 2 ^ N := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos w795580)
          _ ≤ ((w250094 : ℝ) * r) ^ N := by gcongr; exact hu r hr
      _ = ((w250094 : ℝ) * r) ^ (N * b + N) := by rw [← pow_mul, ← pow_add, mul_comm b]
  refine ⟨⟨w795580.trans ?_, fun k => ?_⟩, w795580, ?_, ?_⟩
  · exact (Nat.le_add_left N (N * b)).trans (Nat.le_mul_of_pos_left _ s.succ_pos)
  · have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    exact e ▸ (w678707 w250094 (N * b + N) s _ hX (hcoeff k)).2.2
  ·
    refine ⟨(Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K : w222586 s) * -q.nextCoeff, ?_, ?_⟩
    · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hK,
        nextCoeff_map (IsFractionRing.injective (w222586 s) (w932981 s)), map_mul, map_neg, map_natCast]
    intro χ r hr hχ
    have w424745 : Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree ≤ N := by
      have : Module.Free (w932981 s) (w932981 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have := Module.finrank_mul_finrank (w932981 s) (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K
      rw [IntermediateField.adjoin.finrank w275887, hK, hqm.natDegree_map] at this
      rw [mul_comm, this]
      exact hN
    have hnext : χ (v671116 q.nextCoeff) = -(Z.map χ).sum := by
      rw [← nextCoeff_map_eq_of_isUnit_leadingCoeff v671116 (hqm.leadingCoeff ▸ isUnit_one),
        ← nextCoeff_map_eq_of_isUnit_leadingCoeff χ ((hqm.map v671116).leadingCoeff ▸ isUnit_one),
        w428092, multiset_prod_X_sub_C_nextCoeff]
    have hs : ‖(Z.map χ).sum‖ ≤ q.natDegree * ((w250094 : ℝ) * r) ^ b := by
      refine (norm_multiset_sum_le _).trans ?_
      have := Multiset.sum_le_card_nsmul ((Z.map χ).map norm) _ fun t ht => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ht
        exact hbound χ r hr hχ w hw
      simpa [hZc] using this
    simp only [map_mul, map_neg, map_natCast, hnext, neg_neg, norm_mul, Complex.norm_natCast]
    calc (Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
        ≤ (Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree : ℕ) * ((w250094 : ℝ) * r) ^ b := by
          push_cast; rw [mul_assoc]; gcongr
      _ ≤ ((w250094 : ℝ) * r) ^ N * ((w250094 : ℝ) * r) ^ b := by
        gcongr
        exact (Nat.cast_le.2 w424745).trans (w538349 (hu r hr) N)
      _ = ((w250094 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  ·
    by_cases hy0 : y = 0
    · have h0 : ∀ c, v489348 w250094 c (0 : w658516 s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      exact ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, by rw [map_zero]; exact h0 _,
        h0 _⟩
    have w579870 : 0 < q.natDegree := minpoly.natDegree_pos (integralClosure.isIntegral y)
    refine ⟨q.coeff 0, -aeval y (divX q), ?_, ?_, fun _ h => ?_,
      (w725101 s w250094 (N * b + N) (2 * (N * b + N)) (v671116 (q.coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
    · have e : ((aeval y (divX q) : w658516 s) : w384117 s) =
          K.val (aeval (⟨y, hy⟩ : K) ((divX q).map (algebraMap (w222586 s) (w932981 s)))) := by
        rw [← aeval_algHom_apply, aeval_map_algebraMap]
        exact (aeval_algHom_apply (w658516 s).val y _).symm
      exact neg_mem (e ▸ (aeval (⟨y, hy⟩ : K) _).2)
    · have h := congrArg (aeval y) (divX_mul_X_add q)
      rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at h
      linear_combination h
    · have w726112 : IsIntegral (w932981 s) (y : w384117 s) := w567796.tower_top
      have h1 := minpoly.coeff_zero_ne_zero w726112 fun h' => hy0 (Subtype.ext h')
      rw [hF, coeff_map, h, map_zero] at h1
      exact h1 rfl
    intro χ r hr hχ
    have hsum : aeval y (divX q) =
        ∑ i ∈ Finset.range q.natDegree, v671116 (q.coeff (i + 1)) * y ^ i := by
      rw [aeval_eq_sum_range' (n := q.natDegree)
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_divX, Algebra.smul_def]
    rw [hsum, map_neg, map_sum, norm_neg]
    calc ‖∑ i ∈ Finset.range q.natDegree, χ (v671116 (q.coeff (i + 1)) * y ^ i)‖
        ≤ ∑ i ∈ Finset.range q.natDegree,
            ((w250094 : ℝ) * r) ^ (N * b + N) * ((w250094 : ℝ) * r) ^ (N * b) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [map_mul, map_pow, norm_mul, norm_pow]
          refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (by positivity) (by positivity)
          calc ‖χ y‖ ^ i ≤ (((w250094 : ℝ) * r) ^ b) ^ i := by gcongr; exact hH χ r hr hχ
            _ ≤ (((w250094 : ℝ) * r) ^ b) ^ N := by
              gcongr
              · exact one_le_pow₀ (by linarith [hu r hr])
              · have := Finset.mem_range.1 hi; omega
            _ = ((w250094 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, mul_comm b]
      _ ≤ ((w250094 : ℝ) * r) ^ N * (((w250094 : ℝ) * r) ^ (N * b + N) * ((w250094 : ℝ) * r) ^ (N * b)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact (Nat.cast_le.2 w795580).trans (w538349 (hu r hr) N)
      _ = ((w250094 : ℝ) * r) ^ (2 * (N * b + N)) := by rw [← pow_add, ← pow_add]; ring_nf
