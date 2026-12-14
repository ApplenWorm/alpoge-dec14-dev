module
public import P.M28577
public import P.M19023
public import P.M09180

@[expose] public section

noncomputable section
namespace w439130.w329409
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.w056610

namespace v313830

variable {K : Type} [Field K] [CharZero K]

theorem w916673 (O : ValuationSubring K) (R : Subalgebra ℚ K) (w298347 : ∀ r ∈ R, r ∈ O) {x : K}
    (hx : IsIntegral R x) : x ∈ O := by
  let φ : R →+* O := (algebraMap R K).codRestrict O fun r => w298347 r r.2
  have h : IsIntegral O x := by
    simpa using hx.map_of_comp_eq φ (RingHom.id K) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2

theorem w622437 {R S : Subalgebra ℚ K} (hRS : R ≤ S) {x : K} (hx : IsIntegral R x) : IsIntegral S x := by
  simpa using hx.map_of_comp_eq (Subalgebra.inclusion hRS) (RingHom.id K) (by ext; rfl)

theorem w924115 {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

theorem w475290 (F : Derivation ℚ K K) {u s s' P : K} (hu : u ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hP : P ≠ 0) : P ^ 2 * (F u / u) = F (s * (P * u)) * (s' * (P * u⁻¹)) * s⁻¹ * s'⁻¹ -
      P ^ 2 * (F s * s⁻¹) - P * F P := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w319369 (w587883 : w683003 fun _ _ _ _ => True) (O : ValuationSubring K) (R : Subalgebra ℚ K)
    (w718016 : R.FG) (w298347 : ∀ r ∈ R, r ∈ O) (F : Derivation ℚ K K) (hF : ∀ r ∈ R, IsIntegral R (F r)) {h u s s' : K}
    (N : ℕ) (hh : h ≠ 0) (w180800 : h ∈ R) (w023467 : IsIntegral R (F h / h)) (hs : O.valuation s = 1)
    (hs' : O.valuation s' = 1) (w048101 : s ∈ R) (w087550 : s' ∈ R) (ha : s * (h ^ N * u) ∈ R)
    (ha' : s' * (h ^ N * u⁻¹) ∈ R) : F u / u ∈ O := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have w782775 : s' ≠ 0 := fun h0 => by simp [h0] at hs'
  have hP : h ^ N ≠ 0 := pow_ne_zero _ hh
  set R' : Subalgebra ℚ K := R ⊔ Algebra.adjoin ℚ {s⁻¹, s'⁻¹} with hR'
  have w266118 : R ≤ R' := le_sup_left
  have hinv : s⁻¹ ∈ R' ∧ s'⁻¹ ∈ R' :=
    ⟨le_sup_right (a := R) (Algebra.subset_adjoin (by simp)),
      le_sup_right (a := R) (Algebra.subset_adjoin (by simp))⟩
  let w281514 : Subalgebra ℚ K :=
    { O.toSubring with algebraMap_mem' := fun q => w298347 _ (R.algebraMap_mem q) }
  have w961619 : ∀ r ∈ R', r ∈ O := by
    intro r hr
    have hle : R' ≤ w281514 := by
      refine sup_le (fun x hx => w298347 x hx) (Algebra.adjoin_le ?_)
      intro x hx
      rcases hx with rfl | rfl
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs])
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs'])
    exact hle hr
  have w288901 : R'.FG := by
    refine w718016.sup ?_
    simpa using Subalgebra.fg_adjoin_finset (R := ℚ) ({s⁻¹, s'⁻¹} : Finset K)
  have w671410 : ∀ r ∈ R', IsIntegral R' (F r) := by
    have hS : ∀ x ∈ (R : Set K) ∪ {s⁻¹, s'⁻¹}, IsIntegral R' x ∧ IsIntegral R' (F x) := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨w924115 (w266118 hx), w622437 w266118 (hF x hx)⟩
      · have key : ∀ t ∈ R, t⁻¹ ∈ R' → t ≠ 0 → IsIntegral R' (F t⁻¹) := by
          intro t ht hti w846707
          have e : F t⁻¹ = -(F t * (t⁻¹ * t⁻¹)) := by
            rw [Derivation.leibniz_inv, smul_eq_mul]
            ring
          rw [e]
          exact ((w622437 w266118 (hF t ht)).mul
            ((w924115 hti).mul (w924115 hti))).neg
        rcases hx with rfl | rfl
        · exact ⟨w924115 hinv.1, key _ w048101 hinv.1 hs0⟩
        · exact ⟨w924115 hinv.2, key _ w087550 hinv.2 w782775⟩
    intro r hr
    have hr' : r ∈ Algebra.adjoin ℚ ((R : Set K) ∪ {s⁻¹, s'⁻¹}) := by
      rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (w336804 R' F _ hS r hr').2
  have halg : IsAlgebraic R' u := by
    have hc : s * h ^ N ∈ R' := w266118 (R.mul_mem w048101 (R.pow_mem w180800 N))
    have hc0 : s * h ^ N ≠ 0 := mul_ne_zero hs0 hP
    refine ⟨Polynomial.C (⟨s * h ^ N, hc⟩ : R') * Polynomial.X - Polynomial.C ⟨s * (h ^ N * u), w266118 ha⟩,
      ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at this
      apply hc0
      simpa using congrArg Subtype.val this
    · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, mul_assoc]
  have w937357 : IsIntegral R' (h ^ (2 * N) * (F u / u)) := by
    rw [pow_mul', w475290 F hu hs0 w782775 hP]
    have hPR : h ^ N ∈ R := R.pow_mem w180800 N
    refine IsIntegral.sub (IsIntegral.sub ?_ ?_) ?_
    · exact (((w622437 w266118 (hF _ ha)).mul (w924115 (w266118 ha'))).mul
        (w924115 hinv.1)).mul (w924115 hinv.2)
    · exact (w924115 (w266118 (R.pow_mem hPR 2))).mul
        ((w622437 w266118 (hF _ w048101)).mul (w924115 hinv.1))
    · exact (w924115 (w266118 hPR)).mul (w622437 w266118 (hF _ hPR))
  have := w587883 K R' F h u (2 * N) trivial w288901 w671410 (w266118 w180800) hh (w622437 w266118 w023467) halg w937357
  exact w916673 O R' w961619 this

end v313830

open w439130.w329409.v313830 in
theorem w689491 : w755278 := by
  classical
  intro dual ext w587883 G w849866 E _ O g A h u s s' N D w005080 hy hcard hA hh hs hs' hadj hD
  obtain ⟨ι, hfin, ξ, R, hξ, w998198, w718016, w298347, w465604, w603813⟩ := w849866 E O g w005080 hy hcard
  have := Fintype.ofFinite ι
  obtain ⟨w387423, -, w296089⟩ := dual E.K ⊥ ι ξ ((w850248.v791290.w831726 ξ).2 hξ)
  have w218222 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ E.K E.K := fun j => ξ j • w387423 j
  have w947574 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * w387423 j (ξ k) = _
    rw [w296089]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  have w022294 : ∀ j k, ∃ c : ℚ, F j (ξ k) = c • ξ k := fun j k =>
    ⟨if j = k then 1 else 0, by rw [w947574]; split_ifs <;> simp⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext E.K ⊥ E.K ι ξ ((w850248.v791290.w831726 ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, w850248.v791290.w268920, sub_eq_zero]
      simp_rw [w947574]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h), div_mul_cancel₀ _ (w218222 k)]
  have w180920 : Algebra.adjoin ℚ A ≤ R :=
    Algebra.adjoin_le fun a ha => w465604 a trivial (hA a (Set.mem_insert_of_mem _ ha)).1
      (hA a (Set.mem_insert_of_mem _ ha)).2
  have hmem : ∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ R := fun a ha => w180920 (hadj a ha)
  have w147219 := hA h (Set.mem_insert _ _)
  have w220495 : ∀ j, F j u / u ∈ O := fun j =>
    w319369 w587883 O R w718016 w298347 (F j) (w603813 (F j) (w022294 j)).1 N hh (w465604 h trivial w147219.1 w147219.2)
      ((w603813 (F j) (w022294 j)).2 h trivial w147219.1) hs hs' (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (hmem _ (by simp))
  have w639332 : ∀ j, D (ξ j) / ξ j ∈ O := fun j =>
    (O.valuation_le_one_iff _).1 (hD (ξ j) trivial (w998198 j)).1
  have w575570 : D u = ∑ j, D (ξ j) / ξ j * F j u := by
    rw [← w850248.v791290.w268920, ← hsum]
  rw [w575570, Finset.sum_div]
  exact sum_mem fun j _ => by rw [mul_div_assoc]; exact O.mul_mem _ _ (w639332 j) (w220495 j)

end w439130.w329409
