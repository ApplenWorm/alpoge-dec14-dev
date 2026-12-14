import P.M82975
import P.M63667

set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
namespace w341306
open w740558

theorem w740558.v392561 (w582664 : w711768) {n : ℕ} {R K : Type} [CommRing R] [Field K] (f : R →+* K) (O : ValuationSubring K)
    (hO : ∀ x, f x ∈ O) (F : MvPolynomial (Fin n) R) (hF : w209013 F) : w966096 O (map f F) := by
  refine ⟨map (f.codRestrict O hO) F, ?_, ((w582664 n R F).2.2.2.2.2.1 O _).2.2.2.2 hF⟩
  rw [map_map]; rfl

theorem w740558.v233583 (w582664 : w711768) (w281353 : w625984) (ta : w001925) (w733006 : w888585) (la : w962366) {n d : ℕ} (hd : 3 ≤ d)
    {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (H : ℝ) (G : MvPolynomial (Fin n) K) :
    ∃ U : Set (MvPolynomial (Fin n) K), U.Finite ∧ ∀ (F : MvPolynomial (Fin n) (S.integer K)) (g : GL (Fin n) K),
      F.IsHomogeneous d → w209013 F → subst g.val (map (algebraMap (S.integer K) K) F) = G →
      (∀ α, v489348 H (G.coeff α)) → ∃ u : GL (Fin n) (S.integer K), map (algebraMap (S.integer K) K) (subst (u⁻¹).val F) ∈ U := by
  obtain ⟨c', hc'⟩ := ta n d (Module.finrank ℚ K) (by omega)
  by_cases hG : G.IsHomogeneous d ∧ w209013 G ∧ ∀ α, v489348 H (G.coeff α)
  swap
  · refine ⟨∅, Set.finite_empty, fun F g h1 h2 h3 h4 => (hG ⟨?_, ?_, h4⟩).elim⟩
    · rw [← h3]; exact (w582664 n K _).2.2.1 _ _ (h1.map _)
    · rw [← h3]; exact (w582664 n K _).2.2.2.2.1 g (((w582664 n (S.integer K) F).2.2.2.2.2.1 K _).2.2.2.2 h2)
  obtain ⟨b, D, hb, hD, -, t1, t2, -⟩ := hc' K G (max H 1) le_rfl (le_max_right _ _) hG.1 hG.2.1 fun α =>
    ⟨⟨1, one_pos, by rw [Nat.cast_one]; exact le_max_right _ _, by rw [Nat.cast_one, one_mul]; exact (hG.2.2 α).1⟩,
      fun ι => ((hG.2.2 α).2 ι).trans (le_max_left _ _)⟩
  obtain ⟨T, hT⟩ := la n (d * D) K S (Nat.mul_pos (by omega) hD)
  refine ⟨(fun g₀ : GL (Fin n) K => subst g₀.val (C ((b : K) ^ d) * G)) '' T, T.finite_toSet.image _,
    fun F g h1 h2 h3 _ => ?_⟩
  obtain ⟨g', hg'⟩ := v563462 (b : K) (Nat.cast_ne_zero.2 hb.ne') g
  have w860464 := h1.map (algebraMap (S.integer K) K)
  have e : subst g'.val (map (algebraMap (S.integer K) K) F) = C ((b : K) ^ d) * G := by
    rw [← h3, hg']; exact (w582664 n K _).2.2.2.1 _ _ d w860464
  have loc : ∀ v ∉ S, ∀ i j, ((d * D : ℕ) : K) * g'.val i j ∈ (v.valuation K).valuationSubring ∧
      ((d * D : ℕ) : K) * (g'⁻¹).val i j ∈ (v.valuation K).valuationSubring := by
    intro v w573381
    have hO : ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ (v.valuation K).valuationSubring :=
      fun x => S.integer_valuation_le_one K x w573381
    obtain ⟨n1, w570428, w074350⟩ := w733006 n d K (v.valuation K).valuationSubring _ w860464
    refine w074350 g' _ hd (natCast_mem _ _) (fun α => ⟨?_, ?_⟩) ?_ ?_
    · rw [coeff_map]; exact hO _
    · rw [e]
      exact (w281353.1 K 1 _ one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact t1 α⟩ _ (by rw [Nat.cast_one, map_one])
    · rw [Nat.cast_mul]; exact w570428 _ _ (natCast_mem _ _) (n1 (v392561 w582664 _ _ hO F h2))
    · rw [Nat.cast_mul, mul_comm]
      refine (w733006 n d K _ _ ((w582664 n K _).2.2.1 _ _ w860464)).2.1 _ _ (natCast_mem _ _) ?_
      rw [e]; exact t2 _
  obtain ⟨g₀, hg₀, u, hu⟩ := hT g'⁻¹ fun i j =>
    ⟨fun v w573381 => (loc v w573381 i j).2, fun v w573381 => by rw [inv_inv]; exact (loc v w573381 i j).1⟩
  refine ⟨u, g₀, hg₀, ?_⟩
  show subst g₀.val (C ((b : K) ^ d) * G) = _
  rw [((w582664 n (S.integer K) F).2.2.2.2.2.1 K _).1, ← e, (w582664 n K _).2.1, w694462 _ g' g₀ u hu]

theorem w273209 : w711768 → w625984 → w001925 → w888585 → w962366 → w249689 → v949511 := by
  intro w582664 w281353 ta w733006 la w845128 n d hd K _ _ S hS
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
  have hc := hc K rfl N
  generalize (c * ((N : ℝ) * |(discr K : ℝ)|) ^ c : ℝ) = H at hc
  choose U hU hU' using v233583 w582664 w281353 ta w733006 la (n := n) hd S H
  have hf := w451170 (n := n) d _ (NumberField.Embeddings.finite_of_norm_le K ℂ H)
  refine ⟨_, (hf.biUnion fun G _ => hU G).preimage
    (map_injective (algebraMap (S.integer K) K) Subtype.val_injective).injOn, fun F h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := hc (map (algebraMap (S.integer K) K) F) hN (h1.map _) fun O hO => v392561 w582664 _ O (sub O hO) F h2
  obtain ⟨u, hu⟩ := hU' _ F g h1 h2 rfl hg
  refine ⟨subst (u⁻¹).val F, Set.mem_iUnion₂.2 ⟨_, ⟨(w582664 n K _).2.2.1 _ _ (h1.map _), hg⟩, hu⟩, u, ?_⟩
  rw [(w582664 n (S.integer K) F).2.1, u.inv_mul, (w582664 n (S.integer K) F).1]

end w341306
