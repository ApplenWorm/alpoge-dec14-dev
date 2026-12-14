module
public import P.M05035

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open Polynomial

theorem w365340 (M : ℝ) (hM : 1 ≤ M) (Z : Multiset ℂ) (w512847 : ∀ z ∈ Z, ‖z‖ ≤ M) :
    ∀ k, ‖((Z.map fun z => X - C z).prod).coeff k‖ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, pow_zero, mul_one, coeff_one]
    split_ifs <;> simp
  | cons a Z ih =>
    intro k
    have hQ := ih fun z hz => w512847 z (Multiset.mem_cons_of_mem hz)
    have ha : ‖a‖ ≤ M := w512847 a (Multiset.mem_cons_self a Z)
    have hB : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by positivity
    have w332441 : 2 ^ Multiset.card Z * M ^ Multiset.card Z ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
      le_mul_of_one_le_right hB hM
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm]
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      calc ‖((Z.map fun z => X - C z).prod).coeff 0‖ * ‖a‖
          ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := mul_le_mul (hQ 0) ha (norm_nonneg _) hB
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          have : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := by positivity
          rw [pow_succ, pow_succ]; nlinarith
    · rw [coeff_mul_X_sub_C]
      calc ‖((Z.map fun z => X - C z).prod).coeff k - ((Z.map fun z => X - C z).prod).coeff (k + 1) * a‖
          ≤ ‖((Z.map fun z => X - C z).prod).coeff k‖ + ‖((Z.map fun z => X - C z).prod).coeff (k + 1)‖ * ‖a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z + 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
            add_le_add (hQ k) (mul_le_mul (hQ _) ha (norm_nonneg _) hB)
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          rw [pow_succ, pow_succ]; nlinarith

theorem v908056 (M : ℝ) (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ ≤ M) :
    ‖W.sum‖ ≤ Multiset.card W * M := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun w hw => hW w (Multiset.mem_cons_of_mem hw)
    have h2 := hW a (Multiset.mem_cons_self a W)
    push_cast
    linarith [norm_add_le a W.sum]

theorem w538349 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N := by
  have h : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hu N)

theorem w971488 {u : ℝ} (hu : 2 ≤ u) {d N : ℕ} (b : ℕ) (hd : d ≤ N) :
    2 ^ d * (u ^ b) ^ d ≤ u ^ (N * b + N) := by
  calc 2 ^ d * (u ^ b) ^ d ≤ u ^ d * (u ^ b) ^ d := by gcongr
    _ = u ^ (d + b * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ u ^ (N * b + N) := pow_le_pow_right₀ (by linarith) (by nlinarith)

theorem v709899.w719926 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) : (p.map f).nextCoeff = f p.nextCoeff := by
  unfold nextCoeff
  rw [hp.natDegree_map]
  split_ifs <;> simp [coeff_map]

variable {s : ℕ}

theorem w268010 {y a : w384117 s} (hy : IsIntegral (w222586 s) y)
    (ha : aeval a (minpoly (w222586 s) y) = 0) : ∃ φ : w384117 s ≃ₐ[w932981 s] w384117 s, φ y = a := by
  have w726112 : IsIntegral (w932981 s) y := hy.tower_top
  have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (w932981 s) hy
  have w432456 : aeval a (minpoly (w932981 s) y) = 0 := by
    rw [hF, aeval_map_algebraMap]
    exact ha
  exact minpoly.exists_algEquiv_of_root' w726112.isAlgebraic w432456

theorem w796328 (y : w658516 s) :
    ∃ Z : Multiset (w658516 s), (minpoly (w222586 s) y).map v671116 = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (w222586 s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : w384117 s ≃ₐ[w932981 s] w384117 s, φ (y : w384117 s) = (z : w384117 s) := by
  have w567796 : IsIntegral (w222586 s) (y : w384117 s) := y.2
  have w075690 : minpoly (w222586 s) (y : w384117 s) = minpoly (w222586 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (w222586 s) (y : w384117 s)).Monic := minpoly.monic w567796
  set p := (minpoly (w222586 s) (y : w384117 s)).map (algebraMap (w222586 s) (w384117 s)) with w218842
  have w527694 : p.Monic := hqm.map _
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have hp : (p.roots.map fun a => X - C a).prod = p := prod_multiset_X_sub_C_of_monic_of_roots_card_eq w527694 hcard
  have w432456 : ∀ a ∈ p.roots, aeval a (minpoly (w222586 s) (y : w384117 s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, w218842, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (w222586 s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact w432456 a ha⟩
  set Z : Multiset (w658516 s) := p.roots.attach.map fun a => (⟨a.1, hint a.1 a.2⟩ : w658516 s) with w512847
  refine ⟨Z, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (w658516 s) (w384117 s)) Subtype.val_injective
    have hL : ((minpoly (w222586 s) y).map v671116).map (algebraMap (w658516 s) (w384117 s)) = p := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← w075690]
    have hR : ((Z.map fun z => X - C z).prod).map (algebraMap (w658516 s) (w384117 s)) =
        (p.roots.map fun a => X - C a).prod := by
      rw [w512847, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map,
        ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [hL, hR, hp]
  · rw [w512847, Multiset.card_map, Multiset.card_attach, hcard, w218842, hqm.natDegree_map, w075690]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 (w512847 ▸ hz)
    exact w268010 w567796 (w432456 a ha)

end w439130.w966260.w930355

open Polynomial IntermediateField w439130.w966260.w930355 in
theorem w439130.w966260.w930355.w658738 : w439130.w966260.w930355.w722575 := by
  intro w725101 w678707 w250094 b N s K _ y hy hX hN hH
  obtain ⟨Z, w253622, hZc, w667622⟩ := w796328 y
  have hyI : IsIntegral (w222586 s) y := integralClosure.isIntegral y
  have w567796 : IsIntegral (w222586 s) (y : w384117 s) := y.2
  have hqm : (minpoly (w222586 s) y).Monic := minpoly.monic hyI
  have w075690 : minpoly (w222586 s) (y : w384117 s) = minpoly (w222586 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hF : minpoly (w932981 s) (y : w384117 s) =
      (minpoly (w222586 s) y).map (algebraMap (w222586 s) (w932981 s)) := by
    rw [← w075690]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (w932981 s) w567796
  have hK : minpoly (w932981 s) (⟨y, hy⟩ : K) = (minpoly (w222586 s) y).map (algebraMap (w222586 s) (w932981 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (w384117 s)).injective ⟨y, hy⟩).symm
  have w275887 : IsIntegral (w932981 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have w795580 : (minpoly (w222586 s) y).natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := w932981 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have w523757 : ∀ z ∈ Z, v489348 w250094 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := w667622 z hz
    have hint : IsIntegral (w222586 s) (φ (y : w384117 s)) := by
      rw [hφ]
      exact z.2
    have h := (w725101 s w250094 b b y y hX).2.2.2.2.2.2 φ hint hH
    have e : (⟨φ (y : w384117 s), hint⟩ : w658516 s) = z := Subtype.ext hφ
    rwa [e] at h
  have w428092 : ∀ χ : w658516 s →+* ℂ,
      ((minpoly (w222586 s) y).map v671116).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [w253622, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ w250094 * r := fun r hr => by
    have : (2 : ℝ) ≤ w250094 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : w658516 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (v671116 (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((w250094 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact w523757 z hz χ r hr hχ
  have hcoeff : ∀ k, v489348 w250094 (N * b + N) (v671116 ((minpoly (w222586 s) y).coeff k)) := by
    intro k χ r hr hχ
    have e : χ (v671116 ((minpoly (w222586 s) y).coeff k)) = (((Z.map χ).map fun w => X - C w).prod).coeff k := by
      rw [← w428092, coeff_map, coeff_map]
    rw [e]
    refine (w365340 _ (one_le_pow₀ (by linarith [hu r hr])) _ (hbound χ r hr hχ) k).trans ?_
    rw [Multiset.card_map, hZc]
    exact w971488 (hu r hr) b w795580
  refine ⟨⟨w795580.trans ?_, fun k => ?_⟩, w795580, ?_, ?_⟩
  · calc N ≤ N * b + N := Nat.le_add_left _ _
      _ ≤ (s + 1) * (N * b + N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  · have h := (w678707 w250094 (N * b + N) s _ hX (hcoeff k)).2.2
    have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    rw [e]
    exact h
  · have w592256 := trace_eq_finrank_mul_minpoly_nextCoeff (w932981 s) (⟨y, hy⟩ : K)
    refine ⟨(Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K : w222586 s) * -(minpoly (w222586 s) y).nextCoeff, ?_, ?_⟩
    · rw [w592256, hK, nextCoeff_map (IsFractionRing.injective (w222586 s) (w932981 s)), map_mul, map_neg, map_natCast]
    · intro χ r hr hχ
      have hu0 : (0 : ℝ) ≤ w250094 * r := by linarith [hu r hr]
      have hfd : Module.finrank (w932981 s) (w932981 s)⟮(⟨y, hy⟩ : K)⟯ = (minpoly (w222586 s) y).natDegree := by
        rw [IntermediateField.adjoin.finrank w275887, hK, hqm.natDegree_map]
      have : Module.Free (w932981 s) (w932981 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have hmul := Module.finrank_mul_finrank (w932981 s) (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K
      have hnext : χ (v671116 (minpoly (w222586 s) y).nextCoeff) = -(Z.map χ).sum := by
        rw [← v709899.w719926 hqm, ← v709899.w719926 (hqm.map _), w428092,
          multiset_prod_X_sub_C_nextCoeff]
      simp only [map_mul, map_neg, map_natCast]
      rw [hnext, neg_neg, norm_mul, Complex.norm_natCast]
      have hs := v908056 _ _ (hbound χ r hr hχ)
      rw [Multiset.card_map, hZc] at hs
      have w424745 : Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K * (minpoly (w222586 s) y).natDegree ≤ N := by
        rw [mul_comm, ← hfd, hmul]
        exact hN
      have w731127 : ((Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (w222586 s) y).natDegree : ℝ)) ≤ N := by
        exact_mod_cast w424745
      calc (Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
          ≤ (Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) *
            ((minpoly (w222586 s) y).natDegree * ((w250094 : ℝ) * r) ^ b) :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
        _ = ((Module.finrank (w932981 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (w222586 s) y).natDegree : ℝ)) *
            ((w250094 : ℝ) * r) ^ b := by ring
        _ ≤ N * ((w250094 : ℝ) * r) ^ b := mul_le_mul_of_nonneg_right w731127 (pow_nonneg hu0 _)
        _ ≤ ((w250094 : ℝ) * r) ^ N * ((w250094 : ℝ) * r) ^ b :=
            mul_le_mul_of_nonneg_right (w538349 (hu r hr) N) (pow_nonneg hu0 _)
        _ = ((w250094 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  · by_cases hy0 : y = 0
    · have h0 : ∀ c, v489348 w250094 c (0 : w658516 s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      refine ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, ?_, h0 _⟩
      rw [map_zero]
      exact h0 _
    · have w579870 : 0 < (minpoly (w222586 s) y).natDegree := minpoly.natDegree_pos hyI
      refine ⟨(minpoly (w222586 s) y).coeff 0, -aeval y (divX (minpoly (w222586 s) y)), ?_, ?_,
        fun _ h => ?_,
        (w725101 s w250094 (N * b + N) (2 * (N * b + N)) (v671116 ((minpoly (w222586 s) y).coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
      · have e : ((-aeval y (divX (minpoly (w222586 s) y)) : w658516 s) : w384117 s) =
            -aeval (y : w384117 s) (divX (minpoly (w222586 s) y)) := by
          rw [show ((-aeval y (divX (minpoly (w222586 s) y)) : w658516 s) : w384117 s) =
            -((aeval y (divX (minpoly (w222586 s) y)) : w658516 s) : w384117 s) from rfl]
          congr 1
          exact (aeval_algHom_apply (w658516 s).val y _).symm
        have e2 : aeval (y : w384117 s) (divX (minpoly (w222586 s) y)) =
            K.val (aeval (⟨y, hy⟩ : K) ((divX (minpoly (w222586 s) y)).map (algebraMap (w222586 s) (w932981 s)))) := by
          rw [← aeval_algHom_apply, aeval_map_algebraMap]
          rfl
        rw [e, e2]
        exact neg_mem (aeval (⟨y, hy⟩ : K) _).2
      · have h0 := minpoly.aeval (w222586 s) y
        have h := congrArg (aeval y) (divX_mul_X_add (minpoly (w222586 s) y))
        rw [h0, map_add, map_mul, aeval_X, aeval_C] at h
        linear_combination h
      · have w726112 : IsIntegral (w932981 s) (y : w384117 s) := w567796.tower_top
        have w049452 : (y : w384117 s) ≠ 0 := fun h' => hy0 (Subtype.ext h')
        have h1 := minpoly.coeff_zero_ne_zero w726112 w049452
        rw [hF, coeff_map, h, map_zero] at h1
        exact h1 rfl
      · intro χ r hr hχ
        have hu0 : (0 : ℝ) ≤ w250094 * r := by linarith [hu r hr]
        have hsum : aeval y (divX (minpoly (w222586 s) y)) =
            ∑ i ∈ Finset.range (minpoly (w222586 s) y).natDegree, v671116 ((minpoly (w222586 s) y).coeff (i + 1)) * y ^ i := by
          rw [aeval_eq_sum_range' (show (divX (minpoly (w222586 s) y)).natDegree < (minpoly (w222586 s) y).natDegree by
            rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_divX, Algebra.smul_def]
        rw [hsum, map_neg, map_sum, norm_neg]
        calc ‖∑ i ∈ Finset.range (minpoly (w222586 s) y).natDegree,
              χ (v671116 ((minpoly (w222586 s) y).coeff (i + 1)) * y ^ i)‖
            ≤ ∑ i ∈ Finset.range (minpoly (w222586 s) y).natDegree,
              ‖χ (v671116 ((minpoly (w222586 s) y).coeff (i + 1)) * y ^ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (minpoly (w222586 s) y).natDegree,
              ((w250094 : ℝ) * r) ^ (N * b + N) * ((w250094 : ℝ) * r) ^ (N * b) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [map_mul, map_pow, norm_mul, norm_pow]
            refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (pow_nonneg (norm_nonneg _) _) (pow_nonneg hu0 _)
            calc ‖χ y‖ ^ i ≤ (((w250094 : ℝ) * r) ^ b) ^ i := pow_le_pow_left₀ (norm_nonneg _) (hH χ r hr hχ) i
              _ ≤ (((w250094 : ℝ) * r) ^ b) ^ N :=
                pow_le_pow_right₀ (one_le_pow₀ (by linarith [hu r hr])) (by have := Finset.mem_range.1 hi; omega)
              _ = ((w250094 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, Nat.mul_comm b N]
          _ = (minpoly (w222586 s) y).natDegree * (((w250094 : ℝ) * r) ^ (N * b + N) * ((w250094 : ℝ) * r) ^ (N * b)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((w250094 : ℝ) * r) ^ N * (((w250094 : ℝ) * r) ^ (N * b + N) * ((w250094 : ℝ) * r) ^ (N * b)) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.2 w795580).trans (w538349 (hu r hr) N))
              (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu0 _))
          _ = ((w250094 : ℝ) * r) ^ (2 * (N * b + N)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
