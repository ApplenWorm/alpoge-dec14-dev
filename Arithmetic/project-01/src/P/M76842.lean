import P.M16881
import P.M63667
set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain
namespace w341306.w618655
open w740558
section
variable {n D d : ℕ} {R : Type} [CommRing R] {F : MvPolynomial (Fin n) R}
theorem w108747.w942729 (h : ∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) R) * X i ^ N ∈ Ideal.span (insert F (Set.range fun j => pderiv j F)))
    {A : Type} [CommRing A] (f : R →+* A) (u : IsUnit (D : A)) : w209013 (map f F) := by
  intro k _ φ x h0 h1
  funext i
  obtain ⟨N, hN⟩ := h i
  simp only [pderiv_map, eval₂_map] at h0 h1
  have := (Ideal.span_le (I := RingHom.ker (eval₂Hom (φ.comp f) x))).2 (Set.insert_subset h0 (Set.range_subset_iff.2 h1)) hN
  rw [RingHom.mem_ker, map_mul, map_pow, eval₂Hom_X', map_natCast, ← map_natCast φ] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (u.map φ).ne_zero)

theorem w108747.low (hF : F.IsHomogeneous d) (h : ∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) R) * X i ^ N ∈ Ideal.span (insert F (Set.range fun j => pderiv j F)))
    {L : Type} [Field L] (f : R →+* L) (O : ValuationSubring L) (hO : ∀ r, f r ∈ O) : w795810 O ((d * D : ℕ) : L) (map f F) := by
  rintro x hx ⟨i, hi⟩
  obtain ⟨N, hN⟩ := h i
  obtain ⟨a, z, hz, e⟩ := Ideal.mem_span_insert.1 hN
  by_contra! c
  simp only [pderiv_map, eval_map, Nat.cast_mul] at c
  have m (P : MvPolynomial (Fin n) R) : O.valuation (eval₂Hom f x P) ≤ 1 := (O.valuation_le_one_iff _).2 (eval₂_mem (fun _ _ => hO _) hx)
  have k (P) (hP : P ∈ Ideal.span (Set.range fun j => pderiv j F)) : O.valuation (eval₂Hom f x P) < O.valuation (d * D : L) := by
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨j, rfl⟩ := hP
      exact c j
    | zero => rw [map_zero, map_zero]; exact zero_le'.trans_lt (c i)
    | add P Q _ _ hP hQ => rw [map_add]; exact O.valuation.map_add_lt hP hQ
    | smul a P _ hP => rw [smul_eq_mul, map_mul, map_mul]; exact (mul_le_of_le_one_left' (m a)).trans_lt hP
  have := k ((d : MvPolynomial (Fin n) R) * ((D : MvPolynomial (Fin n) R) * X i ^ N)) (by
    rw [e, mul_add, mul_left_comm, ← nsmul_eq_mul d F, ← hF.sum_X_mul_pderiv]
    exact add_mem (Ideal.mul_mem_left _ _ (sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))) (Ideal.mul_mem_left _ _ hz))
  rw [map_mul (eval₂Hom _ _), map_mul (eval₂Hom _ _), map_pow, eval₂Hom_X', map_natCast, map_natCast, ← mul_assoc, map_mul O.valuation _ (x i ^ N), map_pow, hi,
    one_pow, mul_one] at this
  exact lt_irrefl _ this
end

theorem w108747.v233583 (w582664 : w711768) (w733006 : w888585) (la : w962366) {n d D : ℕ} (hd : 3 ≤ d) (hD : 0 < D)
    {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (G : MvPolynomial (Fin n) K) :
    ∃ U : Set (MvPolynomial (Fin n) K), U.Finite ∧ ∀ (F : MvPolynomial (Fin n) (S.integer K)) (g : GL (Fin n) K), F.IsHomogeneous d →
      (∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) (S.integer K)) * X i ^ N ∈ Ideal.span (insert F (Set.range fun j => pderiv j F))) →
      subst g.val (map (algebraMap (S.integer K) K) F) = G → ∃ u : GL (Fin n) (S.integer K), map (algebraMap (S.integer K) K) (subst (u⁻¹).val F) ∈ U := by
  by_cases hG : ∃ (F : MvPolynomial (Fin n) (S.integer K)) (g : GL (Fin n) K), F.IsHomogeneous d ∧
      (∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) (S.integer K)) * X i ^ N ∈ Ideal.span (insert F (Set.range fun j => pderiv j F))) ∧
      subst g.val (map (algebraMap (S.integer K) K) F) = G
  swap
  · exact ⟨∅, Set.finite_empty, fun F g h1 h2 h3 => (hG ⟨F, g, h1, h2, h3⟩).elim⟩
  obtain ⟨F₁, g₁, w456038, w475049, w303567⟩ := hG
  obtain ⟨T, hT⟩ := la n (d * D) K S (Nat.mul_pos (by omega) hD)
  refine ⟨(fun g₀ : GL (Fin n) K => subst g₀.val (map (algebraMap (S.integer K) K) F₁)) '' T, T.finite_toSet.image _, fun F g h1 h2 h3 => ?_⟩
  obtain ⟨g', e⟩ : ∃ g' : GL (Fin n) K, subst g'.val (map (algebraMap (S.integer K) K) F) = map (algebraMap (S.integer K) K) F₁ := ⟨g * g₁⁻¹, by
    rw [Units.val_mul, ← (w582664 n K _).2.1, h3, ← w303567, (w582664 n K _).2.1, Units.mul_inv, (w582664 n K _).1]⟩
  have loc : ∀ v ∉ S, ∀ i j, ((d * D : ℕ) : K) * g'.val i j ∈ (v.valuation K).valuationSubring ∧
      ((d * D : ℕ) : K) * (g'⁻¹).val i j ∈ (v.valuation K).valuationSubring := by
    intro v w573381
    have hO : ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ (v.valuation K).valuationSubring :=
      fun x => S.integer_valuation_le_one K x w573381
    refine (w733006 n d K (v.valuation K).valuationSubring _ (h1.map (algebraMap (S.integer K) K))).2.2 g' _ hd (natCast_mem _ _) (fun α => ⟨?_, ?_⟩)
      (w108747.low h1 h2 _ _ hO) ?_
    · rw [coeff_map]; exact hO _
    · rw [e, coeff_map]; exact hO _
    · rw [e]; exact w108747.low w456038 w475049 _ _ hO
  obtain ⟨g₀, hg₀, u, hu⟩ := hT g'⁻¹ fun i j =>
    ⟨fun v w573381 => (loc v w573381 i j).2, fun v w573381 => by rw [inv_inv]; exact (loc v w573381 i j).1⟩
  refine ⟨u, g₀, hg₀, ?_⟩
  show subst g₀.val (map (algebraMap (S.integer K) K) F₁) = _
  rw [((w582664 n (S.integer K) F).2.2.2.2.2.1 K _).1, ← e, (w582664 n K _).2.1, w694462 _ g' g₀ u hu]

theorem w186981 : w711768 → w625984 → w888585 → w962366 → w249689 → w486896 := by
  intro w582664 w281353 w733006 la w845128 n d hd K _ _ S hS D w109557
  obtain ⟨M, E, hM, hE⟩ : ∃ (M : ℕ) (E : S.integer K), 0 < M ∧ (M : S.integer K) = E * D := by
    obtain ⟨y, w253539, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic (D : K)⁻¹)).exists_integral_multiple
    have w872993 : (D : K) ≠ 0 := fun z => w109557 (Subtype.ext z)
    refine ⟨y.natAbs * y.natAbs, y * ⟨y • (D : K)⁻¹, fun v _ => (w281353.1 K 1 _ one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact hy⟩ (v.valuation K).valuationSubring
      (by rw [Nat.cast_one, map_one])⟩, Nat.mul_pos (Int.natAbs_pos.2 w253539) (Int.natAbs_pos.2 w253539), ?_⟩
    rw [← Int.cast_natCast, Int.natAbs_mul_self, Int.cast_mul, mul_assoc]
    congr 1
    refine Subtype.ext ?_
    show (y : K) = y • (D : K)⁻¹ * D
    rw [zsmul_eq_mul, inv_mul_cancel_right₀ w872993]
  have hN : 0 < ∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal := Finset.prod_pos fun w _ =>
    Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have sub : ∀ O : ValuationSubring K, O.valuation ((∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 →
      ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ O := by
    intro O hO x
    rcases (w281353.2 K).1 O with rfl | ⟨v, rfl⟩
    · exact ValuationSubring.mem_top _
    · exact S.integer_valuation_le_one K x fun w573381 => (w281353.2 K).2 hS.toFinset v (hS.mem_toFinset.2 w573381) hO
  generalize (∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal) = N at hN sub
  obtain ⟨c, hc⟩ := w845128 n d (Module.finrank ℚ K) hd
  have hc := hc K rfl (N * M)
  generalize (c * (((N * M : ℕ) : ℝ) * |(discr K : ℝ)|) ^ c : ℝ) = H at hc
  choose U hU hU' using w108747.v233583 w582664 w733006 la (n := n) hd hM S
  have hf := w451170 (n := n) d _ (NumberField.Embeddings.finite_of_norm_le K ℂ H)
  refine ⟨_, (hf.biUnion fun G _ => hU G).preimage
    (map_injective (algebraMap (S.integer K) K) Subtype.val_injective).injOn, fun F h1 h2 => ?_⟩
  replace h2 : ∀ i, ∃ N : ℕ, (M : MvPolynomial (Fin n) (S.integer K)) * X i ^ N ∈ Ideal.span (insert F (Set.range fun j => pderiv j F)) := fun i =>
    (h2 i).imp fun N h => by
      rw [← map_natCast (C : S.integer K →+* MvPolynomial (Fin n) (S.integer K)), hE, map_mul, mul_assoc, ← smul_eq_C_mul _ D]
      exact Ideal.mul_mem_left _ _ h
  obtain ⟨g, hg⟩ := hc (map (algebraMap (S.integer K) K) F) (Nat.mul_pos hN hM) (h1.map _) fun O hO => by
    rw [Nat.cast_mul, map_mul] at hO
    have a := (O.valuation_le_one_iff _).2 (natCast_mem O N)
    have b := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m := sub O (a.antisymm (hO.ge.trans (mul_le_of_le_one_right' b)))
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, w108747.w942729 h2 _ ((O.valuation_eq_one_iff _).2 (b.antisymm (hO.ge.trans (mul_le_of_le_one_left' a))))⟩
  obtain ⟨u, hu⟩ := hU' _ F g h1 h2 rfl
  refine ⟨subst (u⁻¹).val F, Set.mem_iUnion₂.2 ⟨_, ⟨(w582664 n K _).2.2.1 _ _ (h1.map _), hg⟩, hu⟩, u, ?_⟩
  rw [(w582664 n (S.integer K) F).2.1, u.inv_mul, (w582664 n (S.integer K) F).1]

end w341306.w618655
