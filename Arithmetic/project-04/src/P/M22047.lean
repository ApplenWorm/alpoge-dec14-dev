import P.M24855

namespace w439130.v518328

open MvPolynomial w705092 w705092.Cone w705092.w374723

namespace w961128

variable {K σ : Type} [Field K] [CharZero K] {O : ValuationSubring K}

theorem w713358 {y : σ → K} (h : w032380 O y) (P : MvPolynomial σ ℚ) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using h.1 a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h.2 i)

theorem w936188 [Fintype σ] [DecidableEq σ] (δ : Derivation ℚ K K) (y : σ → K) (P : MvPolynomial σ ℚ) :
    δ (aeval y P) = ∑ l, aeval y (pderiv l P) * δ (y l) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp [hp, add_mul, Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply, apply_ite, mul_assoc]

theorem w061442 {y : σ → K} (h : w032380 O y) (d : ℕ) : ∀ P : MvPolynomial σ ℚ, P ≠ 0 → P.totalDegree < d →
    O.valuation (aeval y P) < 1 → ∃ (Q : MvPolynomial σ ℚ) (j : σ), O.valuation (aeval y Q) < 1 ∧
      O.valuation (aeval y (pderiv j Q)) = 1 := by
  classical
  induction d with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro P h₀ hd small
    by_cases const : ∀ m ∈ P.support, ∀ j, m j = 0
    · rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff σ P).2 const)] at h₀ small
      have ne : ((P.coeff 0 : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.2 fun e => h₀ (by rw [e, C_0])
      have := (O.valuation_le_one_iff _).2 (h.1 (P.coeff 0)⁻¹)
      rw [Rat.cast_inv, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ne))] at this
      exact absurd small (not_lt.2 (by simpa using this))
    simp only [not_forall] at const
    obtain ⟨m, hm, j, hj⟩ := const
    refine (((O.valuation_le_one_iff _).2 (w713358 h (pderiv j P))).eq_or_lt).elim (fun e => ⟨P, j, small, e⟩)
      (ih _ (fun e => ?_) ?_)
    · have := coeff_pderiv (i := j) P (m - Finsupp.single j 1)
      rw [e, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))] at this
      exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) (this.symm.trans (by simp))
    · have pos : 0 < d := by
        have := (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hj)).trans
          (le_totalDegree hm)
        omega
      refine (Finset.sup_lt_iff pos).2 fun a ha => ?_
      rw [mem_support_iff, coeff_pderiv] at ha
      have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul ha))
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
      omega

theorem w559964 {n : ℕ} (X : w523590 n) {O : ValuationSubring X.K} (h : w032380 O X.τ) {φ : X.K} (hφ : φ ∉ O)
    (w050415 : ∀ i, ∀ w ∈ O, X.D i w ∈ O) : w556954 n O := by
  have le := fun {a : X.K} (ha : a ∈ O) => (O.valuation_le_one_iff a).2 ha
  obtain ⟨P, P₀, hP⟩ : ∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ O.valuation (aeval X.τ P) < 1 := by
    obtain ⟨a, a₀, p, monic, root⟩ := (X.basis.isAlgebraic.isAlgebraic φ).exists_integral_multiple
    have sub : ∀ a : Algebra.adjoin ℚ (Set.range X.τ), ∃ P : MvPolynomial (Fin n) ℚ, aeval X.τ P = a := fun a =>
      (Algebra.adjoin_range_eq_range_aeval ℚ X.τ).le a.2
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O (a • φ) from
      ⟨p.map ((algebraMap _ X.K).codRestrict O fun a => (sub a).elim fun P e => show a.1 ∈ O from e ▸ w713358 h P),
        monic.map _, by rw [Polynomial.eval₂_map]; exact root⟩)
    obtain ⟨P, e⟩ := sub a
    refine ⟨P, fun z => a₀ (Subtype.ext (by rw [← e, z, map_zero]; rfl)), (le (w713358 h P)).lt_of_ne fun one => hφ ?_⟩
    have : (a : X.K) * φ ∈ O := (show (c : X.K) = a * φ from hc) ▸ c.2
    rwa [← O.valuation_le_one_iff, map_mul, ← e, one, one_mul, O.valuation_le_one_iff] at this
  obtain ⟨Q, j, small, unit⟩ := w061442 h _ P P₀ (Nat.lt_succ_self _) hP
  have hQ : X.D j (aeval X.τ Q) = aeval X.τ (pderiv j Q) := by simp [w936188, X.dual j]
  have w752463 := w713358 h Q
  rw [← hQ] at unit
  generalize aeval X.τ Q = c at small unit w752463
  have c₀ : c ≠ 0 := fun e => by simp [e] at unit
  have prod : ∀ i {a b : X.K}, O.valuation a < 1 → O.valuation b < 1 → O.valuation (X.D i (a * b)) < 1 := by
    intro i a b ha hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    exacts [(mul_le_of_le_one_right' (le (w050415 i _ ((O.valuation_le_one_iff _).1 hb.le)))).trans_lt ha,
      (mul_le_of_le_one_right' (le (w050415 i _ ((O.valuation_le_one_iff _).1 ha.le)))).trans_lt hb]
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := j.pos; omega⟩
  have h' : w032380 O (X.τ ∘ j.succAbove) := ⟨h.1, fun l => h.2 _⟩
  refine ⟨h.1, fun e => hφ (e ▸ trivial), X.τ ∘ j.succAbove, h'.2, fun g g₀ => ?_⟩
  refine (le (w713358 h' g)).eq_or_lt.resolve_right fun lt => ?_
  obtain ⟨g, l, lt, one⟩ := w061442 h' _ g g₀ (Nat.lt_succ_self _) lt
  have d₀ : X.D j (aeval (X.τ ∘ j.succAbove) g) = 0 := by simp [w936188, X.dual j, (j.succAbove_ne _).symm]
  have d₁ : X.D (j.succAbove l) (aeval (X.τ ∘ j.succAbove) g) = aeval (X.τ ∘ j.succAbove) (pderiv l g) := by
    simp [w936188, X.dual (j.succAbove l)]
  rw [← d₁] at one
  generalize aeval (X.τ ∘ j.succAbove) g = x at lt one d₀
  have x₀ : x ≠ 0 := fun e => by simp [e] at one
  refine (prod (j.succAbove l) small (b := x / c) (lt_of_not_ge fun ge => ?_)).ne (by rwa [mul_div_cancel₀ _ c₀])
  have mem : c / x ∈ O := by
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀]
    exact inv_le_one_of_one_le₀ ge
  rw [← mul_div_cancel₀ c x₀, Derivation.leibniz, d₀, smul_zero, add_zero, smul_eq_mul, map_mul] at unit
  exact ((mul_le_of_le_one_right' (le (w050415 j _ mem))).trans_lt lt).ne unit

end w961128

open w961128 in
theorem w038697 : w961128 := by
  intro normal w815428 w727006 n X A fg smooth w348245 mem w107538 φ hφ
  have : Algebra.FiniteType ℚ A := A.fg_iff_finiteType.1 fg
  have closed : IsIntegrallyClosed A := .of_localization_maximal fun p _ _ =>
    have := Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime p) p.primeCompl
    have := Algebra.EssFiniteType.comp ℚ A (Localization.AtPrime p)
    have := Algebra.FormallySmooth.of_isLocalization (Rₘ := Localization.AtPrime p) p.primeCompl
    have := Algebra.FormallySmooth.comp ℚ A (Localization.AtPrime p)
    normal _
  obtain ⟨S, le, val, w718459, hS⟩ :=
    w815428 X.K A.toSubring (Algebra.FiniteType.isNoetherianRing ℚ A) closed w348245 φ hφ
  let O : ValuationSubring X.K := ⟨S, val⟩
  have w050415 : ∀ i, ∀ w ∈ O, X.D i w ∈ O := fun i w hw => by
    obtain ⟨b, hb, s, hs, -, inv, rfl⟩ := w718459 w hw
    rw [Derivation.leibniz, Derivation.leibniz_inv]
    exact S.add_mem (S.mul_mem (le hb) (S.mul_mem (S.neg_mem (S.pow_mem inv 2)) (le (w107538 i s hs))))
      (S.mul_mem inv (le (w107538 i b hb)))
  have div := w559964 X (O := O) ⟨fun q => le (A.algebraMap_mem q), fun i => le (mem i)⟩ hS w050415
  have units : ∀ u : Fin n → X.K, (∀ l, O.valuation (u l) = 1) → w927390 X.D u ∈ O := fun u hu => by
    rw [w927390, Matrix.det_apply']
    refine sum_mem fun τ _ => mul_mem (intCast_mem _ _) (prod_mem fun l _ => ?_)
    rw [Matrix.of_apply, ← O.valuation_le_one_iff, map_div₀, hu, div_one, O.valuation_le_one_iff]
    exact w050415 _ _ ((O.valuation_le_one_iff _).1 (hu l).le)
  refine ⟨O, div, fun w hw => le hw, hS, fun u => ⟨units u, fun π hπ => ?_⟩⟩
  rcases eq_or_ne π 0 with rfl | π₀
  · simp
  obtain ⟨u₀, h₀, h⟩ := (w727006 n X O).2.2 π π₀ div hπ
  exact (O.valuation_le_one_iff _).1 ((h u).trans (by simpa using units u₀ h₀))

end w439130.v518328
