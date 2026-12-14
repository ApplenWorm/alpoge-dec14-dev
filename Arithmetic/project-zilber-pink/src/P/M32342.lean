import P.M76023
import P.M56155

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.v511044
open Polynomial IntermediateField NumberField
variable {l : ℕ} [Fact l.Prime]

theorem v418731 {K Ω : Type} [Field K] [Infinite K] [Field Ω] [Algebra K Ω] [Algebra.IsSeparable K Ω] (s : Finset Ω) :
    ∃ α : Ω, ∀ b ∈ s, b ∈ K⟮α⟯ := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons b s _ ih =>
    obtain ⟨α, h⟩ := ih
    obtain ⟨γ, e⟩ := Field.primitive_element_inf_aux K α b
    exact ⟨γ, (Finset.forall_mem_cons _ _).2 ⟨e.le (subset_adjoin _ _ (by simp)), fun u m => e.le (adjoin.mono _ _ _ (by simp) (h u m))⟩⟩
theorem v651521 (γ : PadicAlgCl l) : ∃ β, β ∉ ℚ_[l]⟮γ⟯ := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[l]) γ)
  obtain ⟨r, a, b⟩ := Nat.exists_infinite_primes (Module.finrank ℚ_[l] ℚ_[l]⟮γ⟯ + 1)
  obtain ⟨β, e⟩ := IsAlgClosed.exists_pow_nat_eq (l : PadicAlgCl l) b.pos
  refine ⟨β, fun m => ?_⟩
  have := minpoly.natDegree_le (A := ℚ_[l]) (⟨β, m⟩ : ℚ_[l]⟮γ⟯)
  rw [← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime b (a := (l : ℚ_[l])) fun c z => b.ne_one (by
    exact_mod_cast Int.eq_one_of_mul_eq_one_right r.cast_nonneg ((c.valuation_pow r).symm.trans (z ▸ Padic.valuation_p))))
      (Subtype.ext (by simp [e])) (monic_X_pow_sub_C _ b.ne_zero), natDegree_X_pow_sub_C] at this
  omega
theorem w305471 {G : ℤ_[l][X]} (m : G.Monic) {α : PadicAlgCl l} (h : aeval α G = 0) {c : ℤ_[l]} (n : G.eval c ≠ 0) : ∃ N, ∀ f w : ℤ_[l][X],
    f.Monic → f.natDegree = G.natDegree + 1 → f = (X - C c) * G + C ((l : ℤ_[l]) ^ N) * w →
      (∃ x : PadicAlgCl l, aeval x f = 0 ∧ α ∈ ℚ_[l]⟮x⟯) ∧ ∃ y : ℤ_[l], aeval y f = 0 := by
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[l]) (A := PadicAlgCl l)
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 (((minpoly ℚ_[l] α).rootSet_finite (PadicAlgCl l)).diff (t := {α})).isClosed.isOpen_compl
    α fun h => h.2 rfl
  have w586492 := norm_pos_iff.2 n
  have T := (monic_X_sub_C c).mul m
  have e0 : 0 < (δ / max ‖α‖ 1) ^ (G.natDegree + 1) / ((G.natDegree + 1 : ℕ) + 1) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min e0 (show 0 < (‖G.eval c‖ / 2) ^ 2 by positivity))
    (PadicInt.norm_natCast_lt_one_iff.2 (dvd_refl l))
  have k : ∀ u : ℤ_[l], ‖(l : ℤ_[l]) ^ N * u‖ < _ := fun u => ((norm_mul_le_of_le (norm_pow _ _).le u.norm_le_one).trans_eq
    (mul_one _)).trans_lt hN
  refine ⟨N, fun f w a b e => ⟨?_, (hensels_lemma (a := c) ?_).imp fun _ => And.left⟩⟩
  · have d : (((X - C c) * G).map (algebraMap ℤ_[l] ℚ_[l])).natDegree = G.natDegree + 1 := by
      rw [T.natDegree_map, (monic_X_sub_C c).natDegree_mul m, natDegree_X_sub_C, add_comm]
    obtain ⟨x, x1, w838305⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt e0 (a := α) (by
      rw [aeval_map_algebraMap, map_mul, h, mul_zero]) (T.map _) (a.map _) ((a.natDegree_map _).trans (b.trans d.symm)) (fun i => by
        rw [coeff_map, coeff_map, ← map_sub, e, coeff_add, add_sub_cancel_left, coeff_C_mul]
        exact (k _).trans_le (min_le_left _ _)) (IsAlgClosed.splits _)
    rw [d, mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) (by omega),
      div_mul_cancel₀ _ (by positivity)] at w838305
    exact ⟨x, (aeval_map_algebraMap ℚ_[l] x f).symm.trans (mem_aroots.1 x1).2, IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ α)
      (IsAlgClosed.splits _) (i x) fun y u v => w838305.trans_le (not_lt.1 fun z => hδ (mem_ball_iff_norm'.2 z)
        ⟨(isConjRoot_iff_mem_minpoly_rootSet (i α)).1 u, v.symm⟩)⟩
  have a1 := (k (w.eval c)).trans_le (min_le_right _ _)
  have a2 := (k (w.derivative.eval c)).trans_le (min_le_right _ _)
  have a3 := norm_sub_le (G.eval c + (l : ℤ_[l]) ^ N * w.derivative.eval c) ((l : ℤ_[l]) ^ N * w.derivative.eval c)
  simp only [e, coe_aeval_eq_eval, derivative_add, derivative_mul, derivative_X_sub_C, derivative_C, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, zero_add, one_mul, add_zero, add_sub_cancel_right] at a3 ⊢
  exact a1.trans_le (pow_le_pow_left₀ (by positivity) (by nlinarith [(G.eval c).norm_le_one]) 2)
theorem w628094 (D : ℤ_[l][X]) (N : ℕ) : ∃ (v : ℤ[X]) (w : ℤ_[l][X]), v.degree ≤ D.degree ∧
    v.map (algebraMap ℤ ℤ_[l]) - D = C ((l : ℤ_[l]) ^ N) * w := by
  obtain ⟨v, a, b⟩ := exists_degree_eq_of_mem_lifts (mem_lifts_of_surjective (ZMod.ringHom_surjective
    ((PadicInt.toZModPow N).comp (algebraMap ℤ ℤ_[l]))) (D.map (PadicInt.toZModPow N)))
  exact ((C_dvd_iff_dvd_coeff _ (v.map (algebraMap ℤ ℤ_[l]) - D)).2 fun i => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, Polynomial.map_map, a, sub_self,
      coeff_zero]).elim fun w e => ⟨v, w, b.trans_le degree_map_le, e⟩
theorem v185148 (α : PadicAlgCl l) (n : ℕ) : ∃ f : ℤ[X], f.Monic ∧ f.natDegree.Prime ∧ n < f.natDegree ∧ Irreducible f ∧
    (∀ z : ℂ, aeval z f = 0 → starRingEnd ℂ z = z) ∧ (∃ x : PadicAlgCl l, aeval x f = 0 ∧ α ∈ ℚ_[l]⟮x⟯) ∧ ∃ y : ℤ_[l], aeval y f = 0 := by
  obtain ⟨y, w253539, g, g1, g2⟩ := ((IsFractionRing.isAlgebraic_iff ℤ_[l] ℚ_[l] _).2
    (Algebra.IsAlgebraic.isAlgebraic α)).exists_integral_multiple
  obtain ⟨p, p1, hp⟩ := Nat.exists_infinite_primes (g.natDegree + (n + l) + 1)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt (show g.natDegree < p by omega)
  have G := g1.mul (monic_X_pow e)
  rw [← natDegree_X_pow (R := ℤ_[l]) e, ← g1.natDegree_mul (monic_X_pow e)] at he
  obtain ⟨c, hc⟩ := not_forall.1 fun z : ∀ c, (g * X ^ e).eval c = eval c 0 => G.ne_zero (Polynomial.funext z)
  obtain ⟨N, hN⟩ := w305471 G (α := y • α) (by rw [map_mul, aeval_def, g2, zero_mul]) (eval_zero (x := c) ▸ hc)
  obtain ⟨u, hu⟩ := ((PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2
    (show l ≠ p by omega)))).pow 2).exists_right_inv
  have w849597 : ∀ {R : Type} [CommRing R] (a b : R) {v : R[X]}, v.degree < p → (C a + C b * v).degree < p := fun a b v h =>
    (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (Nat.cast_pos.2 hp.pos)) (by
      rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans_lt h))
  have T := (monic_X_sub_C c).mul G
  have d : ((X - C c) * (g * X ^ e)).degree = (p : WithBot ℕ) := by
    rw [degree_eq_natDegree T.ne_zero, (monic_X_sub_C c).natDegree_mul G, natDegree_X_sub_C, add_comm, he]
  obtain ⟨v, w, v1, v2⟩ := w628094 (C (-u * p) + C u * ((X - C c) * (g * X ^ e) - X ^ p)) N
  replace v1 := v1.trans_lt (w849597 _ _ (d ▸ degree_sub_lt_left (d.trans (degree_X_pow p).symm) T.ne_zero (T.trans (monic_X_pow p).symm)))
  have dX : ∀ {v : ℤ[X]}, v.degree < p → (X ^ p + v).degree = (p : WithBot ℕ) := fun h =>
    (degree_add_eq_left_of_degree_lt (h.trans_eq (degree_X_pow p).symm)).trans (degree_X_pow p)
  obtain ⟨r, r1, r2⟩ := v029958 (m := p ^ 2 * l ^ N) (mul_pos (pow_pos hp.pos 2) (pow_pos (Fact.out : l.Prime).pos N))
    ((dX (w849597 (p : ℤ) (p ^ 2) v1)).trans (congrArg _ he))
  rw [← he] at r1
  have a := w849597 (p : ℤ) (p ^ 2) ((degree_add_le v _).trans_lt (max_lt v1 (w849597 (0 : ℤ) (l ^ N) r1)))
  have m := monic_X_pow_add a
  have b := natDegree_eq_of_degree_eq_some (dX a)
  have P := Nat.prime_iff_prime_int.1 hp
  obtain ⟨⟨x, x1, w838305⟩, t, t1⟩ := hN _ (C ((p : ℤ_[l]) ^ 2) * (w + r.map (algebraMap ℤ _))) (m.map (algebraMap ℤ _))
    ((m.natDegree_map _).trans (b.trans he)) (by
      have := congrArg C hu
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, map_pow, map_mul, map_neg, map_natCast,
        map_zero, map_one, Polynomial.map_natCast, Polynomial.map_zero] at this v2 ⊢
      linear_combination (p : ℤ_[l][X]) ^ 2 * v2 + ((X - C c) * (g * X ^ e) - X ^ p - p) * this)
  rw [aeval_map_algebraMap] at x1 t1
  refine ⟨_, m, b.symm ▸ hp, by omega, irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime P.ne_zero).2 P)
    (fun z => P.not_dvd_one (m.leadingCoeff ▸ Ideal.mem_span_singleton.1 z)) (fun i z => ?_) ((Nat.cast_pos.2 hp.pos).trans_eq
      (dX a).symm) (fun z => ?_) m.isPrimitive, fun z u => r2 z (.trans (congrArg _ (by simp; ring)) u), ⟨x, x1, ?_⟩, t, t1⟩
  · rw [dX a, Nat.cast_lt] at z
    rw [Ideal.mem_span_singleton, coeff_add, coeff_X_pow, if_neg z.ne, zero_add]
    exact (C_dvd_iff_dvd_coeff _ _).1 (dvd_add dvd_rfl ((_root_.map_dvd C (dvd_pow_self _ two_ne_zero)).mul_right _)) i
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_add, coeff_X_pow, if_neg hp.pos.ne, zero_add, coeff_add,
      coeff_C_zero, coeff_C_mul, dvd_add_left (dvd_mul_right _ _), sq] at z
    exact P.not_isUnit (P.squarefree _ z)
  · rw [← algebraMap_smul ℚ_[l]] at w838305
    exact inv_smul_smul₀ ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[l] ℚ_[l])).2 w253539) α ▸ smul_mem _ w838305

theorem w397363 : w663842 := fun l _ L _ _ _ j s => by
  classical
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element ℚ L
  have w699888 : ∀ S : IntermediateField ℚ_[l] (PadicAlgCl l), j γ ∈ S → ∀ a, j a ∈ S := fun S h a =>
    (adjoin_simple_le_iff (K := (S.toSubfield.comap j).toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2 h (hγ.ge trivial)
  obtain ⟨β, hβ⟩ := v651521 (j γ)
  obtain ⟨α, hα⟩ := v418731 (K := ℚ_[l]) (insert β (insert (j γ) s))
  obtain ⟨f, m, p, n, ir, re, ⟨x, x1, w838305⟩, y, w223984⟩ := v185148 α (Module.finrank ℚ L)
  replace hα := fun b m => adjoin_simple_le_iff.2 w838305 (hα b m)
  rw [Finset.forall_mem_insert, Finset.forall_mem_insert] at hα
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ (algebraMap ℤ ℂ).injective_int f
    (natDegree_pos_iff_degree_pos.1 p.pos).ne'
  have i : IsIntegral L θ := IsIntegral.tower_top (R := ℤ) ⟨f, m, hθ⟩
  have := adjoin.finiteDimensional i
  have := Module.Free.of_divisionRing L L⟮θ⟯
  have := Module.Free.of_divisionRing ℚ L
  have w086941 : NumberField L⟮θ⟯ := .of_module_finite L _
  have w085608 : aeval (AdjoinSimple.gen L θ) f = 0 := (map_eq_zero (algebraMap L⟮θ⟯ ℂ)).1 ((aeval_algebraMap_apply ℂ _ f).symm.trans hθ)
  have d := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ℚ) (AdjoinSimple.gen L θ))
  rw [← minpoly.eq_of_irreducible_of_monic ((m.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 ir)
    ((aeval_map_algebraMap ℚ _ f).trans w085608) (m.map _), m.natDegree_map, ← Module.finrank_mul_finrank ℚ L, adjoin.finrank i] at d
  have e := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (m.map (algebraMap ℤ L)) (minpoly.dvd L θ
    ((aeval_map_algebraMap L θ f).trans hθ)) ((m.natDegree_map _).trans_le (Nat.le_of_dvd (minpoly.natDegree_pos i)
      (((Nat.Prime.dvd_mul p).1 d).resolve_left (Nat.not_dvd_of_pos_of_lt Module.finrank_pos n))))
  have c : ∀ a : ℚ_[l], algebraMap _ (PadicAlgCl l) a ∈ closure (Set.range ((↑) : ℚ → PadicAlgCl l)) := fun a =>
    map_mem_closure (continuous_algebraMap _ _) (Padic.denseRange_ratCast l a) (Set.forall_mem_range.2 fun q => ⟨q, (map_ratCast _ q).symm⟩)
  have ev : ∀ b ∈ ℚ_[l]⟮x⟯, ∃ P : ℚ_[l][X], ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • x ^ k = b := fun b h => by
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x),
      Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h.imp fun P e => (aeval_eq_sum_range x).symm.trans e
  obtain ⟨j', j'', a1, a2, a3⟩ := v537254 (adjoin.powerBasis i) (by rwa [adjoin.finrank i, ← e, m.natDegree_map])
    ((minpoly_gen L θ).trans e.symm) j (M := ℚ_[l]⟮j γ⟯.toSubfield) (w699888 _ (mem_adjoin_simple_self _ _)) x1
    (y := algebraMap ℤ_[l] _ y) (by rw [aeval_algebraMap_apply, w223984, map_zero]) (fun h => hβ (adjoin_simple_le_iff.2 h hα.1))
    (ℚ_[l]⟮j γ⟯.algebraMap_mem y) (c y) fun a => (ev _ (w699888 _ hα.2.1 a)).elim fun P e => e ▸ sum_mem
      (S := (aeval (R := ℚ) x).toRingHom.range.topologicalClosure) fun k _ => by
        rw [Algebra.smul_def]
        exact mul_mem (closure_mono (t := Set.range fun P : ℚ[X] => aeval x P) (Set.range_subset_iff.2 fun q => ⟨C q, aeval_C x q⟩) (c _))
          (pow_mem (subset_closure (s := Set.range fun P : ℚ[X] => aeval x P) ⟨X, aeval_X x⟩) k)
  refine ⟨L⟮θ⟯.restrictScalars ℚ, w086941, fun a h => L⟮θ⟯.algebraMap_mem ⟨a, h⟩, j', j'', (⟨fun v => InfinitePlace.isReal_iff.2
    (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => ?_))⟩ : IsTotallyReal L⟮θ⟯), a1, fun b h => (ev b (hα.2.2 b h)).elim
      fun P e => e ▸ Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, a2 ▸ map_pow j' _ k⟩), a3⟩
  obtain ⟨P, rfl⟩ := (adjoin.powerBasis i).exists_eq_aeval' a
  rw [aeval_def, hom_eval₂, hom_eval₂]
  exact congrArg₂ P.eval₂ (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal (v.embedding.comp (algebraMap L _))))
    (re _ ((aeval_algHom_apply v.embedding.toIntAlgHom _ f).trans (w085608.symm ▸ map_zero _)))

end w581521.w209888.v511044
