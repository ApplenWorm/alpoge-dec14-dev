import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w209888.v511044
open Polynomial IntermediateField

theorem w962180 {K F Ω : Type} [Field K] [Field F] [Field Ω] [Algebra K F] (h : Normal K F) {i i' : F →+* Ω}
    (e : i'.comp (algebraMap K F) = i.comp (algebraMap K F)) (a : F) : i a ∈ i'.range :=
  (h.splits a).mem_range_of_isRoot (map_ne_zero (minpoly.ne_zero (h.isIntegral a))) (by
    rw [IsRoot, Polynomial.map_map, e, eval_map, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero])
theorem v537254 {L F Ω : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsGalois ℚ L] [NormedField Ω]
    [IsAlgClosed Ω] [CharZero Ω] (b : PowerBasis L F) (hp : (Module.finrank L F).Prime) {f : ℤ[X]}
    (hf : minpoly L b.gen = f.map (algebraMap ℤ L)) (j : L →+* Ω) {M : Subfield Ω} (w630163 : ∀ a, j a ∈ M) {x y : Ω}
    (fx : aeval x f = 0) (w971534 : aeval y f = 0) (xM : x ∉ M) (w220987 : y ∈ M) (w281531 : y ∈ closure (Set.range ((↑) : ℚ → Ω)))
    (w707046 : ∀ a, j a ∈ closure (Set.range fun P : ℚ[X] => aeval x P)) : ∃ j' j'' : F →+* Ω,
    (∀ a, j' (algebraMap L F a) = j a ∧ j'' (algebraMap L F a) = j a) ∧ j' b.gen = x ∧ (∃ a, ‖j' a‖ ≠ ‖j'' a‖) ∧
      ∀ E : Subfield F, E ≠ ⊤ → ∃ i : F →+* Ω, (∃ a, ‖j' a‖ ≠ ‖i a‖) ∧ ∀ a ∈ E, i a = j' a := by
  let _ := j.toAlgebra
  have r : ∀ {R : Type} [Field R] [Algebra L R] {z : R}, aeval z f = 0 → ∃ i : F →ₐ[L] R, i b.gen = z := fun h =>
    ⟨b.lift _ (by rwa [hf, aeval_map_algebraMap]), b.lift_gen _ _⟩
  obtain ⟨j', rfl⟩ := r fx
  obtain ⟨j'', rfl⟩ := r w971534
  have cl : ∀ (i i' : F →+* Ω) a (S : Set Ω), (∀ a, ‖i' a‖ = ‖i a‖) → i a ∈ closure S → (∀ u ∈ S, ∃ c, i c = u ∧ i' c = u) →
      i' a = i a := fun i i' a S h m k => dist_le_zero.1 ((Set.mem_setOf.1 (closure_minimal (t := {u | dist (i' a) u ≤ dist (i a) u})
        (fun u m => (k u m).elim fun c e => by
          have := h (a - c)
          rw [map_sub, map_sub, e.1, e.2, ← dist_eq_norm, ← dist_eq_norm] at this
          exact this.le) (isClosed_le (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)) m)).trans_eq
            (dist_self _))
  have ne : ∃ a, ‖j' a‖ ≠ ‖j'' a‖ := not_forall.1 fun h => xM (cl j''.toRingHom j'.toRingHom _ _ h w281531
    (Set.forall_mem_range.2 fun q => ⟨q, map_ratCast _ _, map_ratCast _ _⟩) ▸ w220987 :)
  have w415444 := isSimpleOrder_of_finrank_prime L F hp
  have w504903 : ∀ (i : F →+* Ω) (S : Subfield Ω) c, c ∉ (⊥ : IntermediateField L F) → (∀ a, i (algebraMap L F a) ∈ S) → i c ∈ S →
      ∀ a, i a ∈ S := fun i S c n u v a => ((w415444.eq_bot_or_eq_top ((S.comap i).toIntermediateField u)).resolve_left
        fun z => n (z.le v)).ge trivial
  refine ⟨j', j'', fun a => ⟨j'.commutes a, j''.commutes a⟩, rfl, ne, fun E n => ?_⟩
  by_cases h : ∀ a ∈ E, a ∈ (⊥ : IntermediateField L F)
  · exact ⟨j'', ne, fun a m => (mem_bot.1 (h a m)).elim fun c e => e ▸ (j''.commutes c).trans (j'.commutes c).symm⟩
  obtain ⟨c, c1, c2⟩ := (not_forall.1 h).imp fun _ => Classical.not_imp.1
  let _ := (j'.toRingHom.comp E.subtype).toAlgebra
  have := Module.Finite.right ℚ E F
  obtain ⟨i, hi⟩ := Fintype.exists_ne_of_one_lt_card (α := F →ₐ[E] Ω) ((Module.finrank_pos.nat_succ_le.lt_of_ne' fun z => n
    (top_unique fun a _ => (mem_bot.1 ((bot_eq_top_iff_finrank_eq_one.2 z).ge trivial : a ∈ (⊥ : IntermediateField E F))).elim
      fun u e => e ▸ u.2)).trans_eq (AlgHom.card E F Ω).symm) ⟨j'.toRingHom, fun _ => rfl⟩
  refine ⟨i, not_forall.1 fun h => hi (AlgHom.coe_ringHom_injective ?_), fun a m => i.commutes ⟨a, m⟩⟩
  obtain ⟨t, ht⟩ := w504903 i j'.toRingHom.fieldRange c c2 (fun a => (w962180 (i' := j) (i := (i : F →+* Ω).comp (algebraMap L F))
    (inferInstance : Normal ℚ L) (Subsingleton.elim _ _) a).elim fun u e => ⟨_, (j'.commutes u).trans e⟩)
      ⟨c, (i.commutes ⟨c, c1⟩).symm⟩ b.gen
  have w085608 : aeval b.gen f = 0 := by rw [← aeval_map_algebraMap L, ← hf, minpoly.aeval]
  obtain ⟨τ, rfl⟩ := r (z := t) (j'.toRingHom.injective ((aeval_algHom_apply j'.toRingHom.toIntAlgHom t f).symm.trans
    ((congrArg (aeval · f) ht).trans ((aeval_algHom_apply (i : F →+* Ω).toIntAlgHom _ f).trans (by rw [w085608, map_zero, map_zero])))))
  rcases w415444.eq_bot_or_eq_top (fixedField ⊤) with z | z
  · have := IsGalois.of_fixedField_eq_bot L F z
    obtain ⟨u, e⟩ := w962180 (i := j'.toRingHom) (i' := j''.toRingHom) this.to_normal (j''.comp_algebraMap.trans j'.comp_algebraMap.symm) b.gen
    exact (xM (e ▸ w504903 j''.toRingHom M b.gen (fun m => (mem_bot.1 m).elim fun a v => xM (by rw [← v, j'.commutes]; exact w630163 a))
      (fun a => (j''.commutes a).symm ▸ w630163 a) w220987 u :)).elim
  rw [show τ b.gen = b.gen from (mem_fixedField_iff _ _).1 (z.ge trivial) (.ofBijective τ τ.bijective) trivial] at ht
  refine RingHom.ext fun a => ?_
  obtain ⟨P, rfl⟩ := b.exists_eq_aeval' a
  rw [aeval_def, hom_eval₂, hom_eval₂, ← ht]
  exact congrArg (P.eval₂ · _) (RingHom.ext fun a => cl j'.toRingHom i _ _ (fun a => (h a).symm) ((j'.commutes a).symm ▸ w707046 a)
    (Set.forall_mem_range.2 fun Q => ⟨aeval b.gen Q, (aeval_algHom_apply j'.toRingHom.toRatAlgHom _ Q).symm,
      (aeval_algHom_apply (i : F →+* Ω).toRatAlgHom _ Q).symm.trans (congrArg (aeval · Q) ht.symm)⟩))
theorem v029958 {n m : ℕ} (m0 : 0 < m) {f : ℤ[X]} (h : f.degree = (n + 1 : ℕ)) : ∃ g : ℤ[X], g.degree < (n + 1 : ℕ) ∧
    ∀ z : ℂ, aeval z (f + C (m : ℤ) * g) = 0 → starRingEnd ℂ z = z := by
  classical
  obtain ⟨K, hK⟩ := ((Finset.range (n + 1)).image fun k : ℕ => |f.eval (2 * k : ℤ)| + 1).bddAbove
  obtain ⟨u, u1, w780697⟩ : ∃ u : ℤ[X], u.natDegree ≤ n ∧ ∀ k < n, u.eval (2 * k : ℤ) * u.eval (2 * (k + 1 : ℕ) : ℤ) < 0 := by
    refine ⟨∏ i ∈ Finset.range n, (X - C (2 * i + 1 : ℤ)), (natDegree_finsetProd_X_sub_C_eq_card _ _).trans_le (by simp), fun k l => ?_⟩
    rw [eval_prod, eval_prod, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 l)]
    simp only [eval_sub, eval_X, eval_C, Nat.cast_succ]
    exact mul_neg_of_neg_of_pos (by nlinarith) (Finset.prod_pos fun i a => by
      have : (i : ℤ) ≠ k := Nat.cast_injective.ne (Finset.ne_of_mem_erase a)
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 this)])
  have g1 : (C K * u).degree < (n + 1 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2
    (((natDegree_C_mul_le _ _).trans u1).trans_lt n.lt_succ_self))
  have d : (f + C (m : ℤ) * (C K * u)).degree = (n + 1 : ℕ) := (degree_add_eq_left_of_degree_lt (h ▸ (by
    rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans_lt g1))).trans h
  have s : ∀ k ≤ n, u.eval (2 * k : ℤ) ≠ 0 → 0 < (f + C (m : ℤ) * (C K * u)).eval (2 * k : ℤ) * u.eval (2 * k : ℤ) := fun k l a => by
    have := abs_lt.1 (Int.add_one_le_iff.1 (hK (Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 l))))
    have k : K ≤ m * K := le_mul_of_one_le_left (by linarith) (by exact_mod_cast m0)
    rw [eval_add, eval_C_mul, eval_C_mul, ← mul_assoc]
    generalize m * K = K' at k
    rcases a.lt_or_gt with a | a
    exacts [mul_pos_of_neg_of_neg (by nlinarith) a, mul_pos (by nlinarith) a]
  refine ⟨_, g1, fun z hz => ?_⟩
  generalize f + C (m : ℤ) * (C K * u) = p at *
  rw [← degree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int] at d
  have p0 := ne_zero_of_coe_le_degree d.ge
  have : ∀ k : Fin n, ∃ r ∈ Set.Ioo (2 * k : ℝ) (2 * (k + 1)), (p.map (algebraMap ℤ ℝ)).eval r = 0 := fun k => by
    have a := w780697 k k.2
    have b : p.eval (2 * k : ℤ) * p.eval (2 * (k + 1 : ℕ) : ℤ) < 0 := neg_of_mul_pos_left ((mul_pos (s k k.2.le
      (left_ne_zero_of_mul a.ne)) (s _ k.2 (right_ne_zero_of_mul a.ne))).trans_eq (mul_mul_mul_comm _ _ _ _)) a.le
    rw [← Int.cast_lt_zero (R := ℝ), Int.cast_mul, ← eq_intCast (algebraMap ℤ ℝ), ← eq_intCast (algebraMap ℤ ℝ),
      ← eval_map_apply, ← eval_map_apply] at b
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one] at b
    exact (mul_neg_iff.1 b).elim (fun c => intermediate_value_Ioo' (by linarith) (Polynomial.continuousOn _) c.symm)
      fun c => intermediate_value_Ioo (by linarith) (Polynomial.continuousOn _) c
  choose r r1 r2 using this
  have c := (Finset.card_le_card_of_injOn (s := Finset.univ) r (fun k _ => Multiset.mem_toFinset.2 ((mem_roots p0).2 (r2 k)))
    (StrictMono.injective fun a b l => (r1 a).2.trans_le (le_trans (by
      have : (a : ℕ) + 1 ≤ b := l
      gcongr; exact_mod_cast this) (r1 b).1.le)).injOn).trans (Multiset.toFinset_card_le _)
  obtain ⟨q, w087246, w105579, -⟩ := exists_prod_multiset_X_sub_C_mul (p.map (algebraMap ℤ ℝ))
  rw [natDegree_eq_of_degree_eq_some d] at w105579
  rw [Finset.card_fin] at c
  obtain ⟨w, rfl⟩ := Splits.mem_range_of_isRoot (w087246 ▸ (Splits.multisetProd (Multiset.forall_mem_map_iff.2 fun _ _ =>
    Splits.X_sub_C _)).mul (.of_natDegree_le_one (by omega))) p0 (i := algebraMap ℝ ℂ) (x := z) (by
      rwa [IsRoot, eval_map_algebraMap, aeval_map_algebraMap])
  exact Complex.conj_ofReal w

end w581521.w209888.v511044
