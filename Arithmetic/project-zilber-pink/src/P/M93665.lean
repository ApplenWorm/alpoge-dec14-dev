import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w643685
open IntermediateField Module Polynomial
def w036667 (x : ℝ) (K : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ K ∧ (finrank ℚ K : ℝ) ≤ Real.exp x
def v593690 (x : ℝ) (d : ℂ) : Prop := ∃ K, w036667 x K ∧ d ∈ K
def w745613 : Prop := ∀ (K : Type) [Field K] [Countable K] [Algebra K ℂ] (d r : ℂ), IsIntegral K d → aeval r (minpoly K d) = 0 →
  ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (algebraMap K ℂ x) = algebraMap K ℂ x) ∧ σ d = r
theorem w423441 (h : ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) : w745613 := by
  intro K _ _ _ d r i z
  have := adjoin.finiteDimensional i
  let φ := (algHomAdjoinIntegralEquiv K i).symm ⟨r, mem_aroots.2 ⟨minpoly.ne_zero i, z⟩⟩
  obtain ⟨σ, e⟩ := h K⟮d⟯.toSubfield (finBasis K K⟮d⟯).equivFun.injective.countable φ.toRingHom
  exact ⟨σ, fun x => (e (algebraMap K K⟮d⟯ x)).trans (φ.commutes x), (e (AdjoinSimple.gen K d)).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen K i _)⟩
variable {x y : ℝ} {K L : IntermediateField ℚ ℂ} {d e : ℂ} {n : ℕ}
theorem w036667.mono (h : w036667 x K) (l : x ≤ y) : w036667 y K := by
  exact ⟨h.1, h.2.trans (Real.exp_le_exp.2 l)⟩
theorem w036667.o153732 (h : w036667 x K) : 0 ≤ x := by
  have := h.1
  exact Real.one_le_exp_iff.1 (le_trans (by exact_mod_cast finrank_pos) h.2)
theorem w236984 : w036667 0 ⊥ := by
  exact ⟨inferInstance, by simp⟩
theorem w036667.v479243 (h : w036667 x K) (k : w036667 y L) : w036667 (x + y) (K ⊔ L) := by
  have := h.1
  have := k.1
  refine ⟨inferInstance, le_trans (Nat.cast_le.2 (finrank_sup_le K L)) ?_⟩
  rw [Real.exp_add, Nat.cast_mul]
  exact mul_le_mul h.2 k.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
theorem w359597 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, v593690 x (f i)) : ∃ K, w036667 (s.card * x) K ∧ ∀ i ∈ s, f i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, by simpa using w236984, by simp⟩
  | insert i s hi ih =>
    obtain ⟨K, w456038, w475049⟩ := ih fun j m => h j (Finset.mem_insert_of_mem m)
    obtain ⟨L, l1, w079641⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨_, (w456038.v479243 l1).mono (le_of_eq (by rw [Finset.card_insert_of_notMem hi]; push_cast; ring)), fun j m => ?_⟩
    rcases Finset.mem_insert.1 m with rfl | m
    exacts [(le_sup_right : L ≤ _) w079641, (le_sup_left : K ≤ _) (w475049 j m)]
theorem w036667.v179057 (h : w036667 x K) (i : IsIntegral K d) (l : (minpoly K d).natDegree ≤ Real.exp y) : ∃ L, w036667 (x + y) L ∧ K ≤ L ∧ d ∈ L := by
  have := h.1
  have := adjoin.finiteDimensional i
  have : FiniteDimensional ℚ K⟮d⟯ := Module.Finite.trans K K⟮d⟯
  refine ⟨K⟮d⟯.restrictScalars ℚ, ⟨this, ?_⟩, fun z m => K⟮d⟯.algebraMap_mem ⟨z, m⟩, mem_adjoin_simple_self K d⟩
  rw [show finrank ℚ (K⟮d⟯.restrictScalars ℚ) = _ from (finrank_mul_finrank ℚ K K⟮d⟯).symm, adjoin.finrank i, Real.exp_add, Nat.cast_mul]
  exact mul_le_mul h.2 l (Nat.cast_nonneg _) (Real.exp_pos _).le
theorem w036667.v485831 (h : w036667 x K) {p : ℂ[X]} (p0 : p ≠ 0) (c : ∀ i, p.coeff i ∈ K) (z : p.eval d = 0) (l : p.natDegree ≤ Real.exp y) :
    ∃ L, w036667 (x + y) L ∧ K ≤ L ∧ d ∈ L := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap K ℂ) p).1 ((lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, c i⟩, rfl⟩)
  rw [eval_map_algebraMap] at z
  rw [natDegree_map] at l
  have q0 : q ≠ 0 := fun e => p0 (by rw [e, Polynomial.map_zero])
  exact h.v179057 (IsAlgebraic.isIntegral ⟨q, q0, z⟩) (le_trans (Nat.cast_le.2 (natDegree_le_of_dvd (minpoly.dvd K d z) q0)) l)
theorem w036667.w059429 (ex : w745613) (h : w036667 x K) (i : IsIntegral ℚ d) (T : Finset ℂ) (l : T.card ≤ Real.exp y)
    (o : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x = x) → σ d ∈ T) : ∃ L, w036667 (x + y) L ∧ K ≤ L ∧ d ∈ L := by
  classical
  refine h.v179057 i.tower_top (le_trans (Nat.cast_le.2 ?_) l)
  rw [← card_rootSet_eq_natDegree (minpoly.irreducible (A := K) i.tower_top).separable (IsAlgClosed.splits (k := ℂ) _), ← Set.toFinset_card]
  refine Finset.card_le_card fun r m => ?_
  have := h.1
  have := (finBasis ℚ K).equivFun.injective.countable
  obtain ⟨σ, a, rfl⟩ := ex K d r i.tower_top (aeval_eq_zero_of_mem_rootSet (Set.mem_toFinset.1 m))
  exact o σ fun x m => a ⟨x, m⟩
theorem v593690.mono (h : v593690 x d) (l : x ≤ y) : v593690 y d := by
  exact h.imp fun _ a => ⟨a.1.mono l, a.2⟩
theorem v593690.v224196 (h : v593690 x d) (k : v593690 y e) {c : ℂ} (m : ∀ K : IntermediateField ℚ ℂ, d ∈ K → e ∈ K → c ∈ K) : v593690 (x + y) c := by
  obtain ⟨⟨K, w456038, w475049⟩, L, l1, w079641⟩ := And.intro h k
  exact ⟨_, w456038.v479243 l1, m _ ((le_sup_left : K ≤ _) w475049) ((le_sup_right : L ≤ _) w079641)⟩
theorem v593690.map (h : v593690 x d) (σ : ℂ ≃+* ℂ) : v593690 x (σ d) := by
  obtain ⟨K, ⟨w450000, w456038⟩, w475049⟩ := h
  let e := (K.equivMap σ.toRingHom.toRatAlgHom).toLinearEquiv
  exact ⟨K.map σ.toRingHom.toRatAlgHom, ⟨e.finiteDimensional, e.finrank_eq ▸ w456038⟩, d, w475049, rfl⟩
theorem v593690.v587328 (h : v593690 x (d ^ n)) (n0 : 0 < n) (l : n ≤ Real.exp y) : v593690 (x + y) d := by
  obtain ⟨K, w456038, w475049⟩ := h
  refine (w456038.v485831 (X_pow_sub_C_ne_zero n0 (d ^ n)) (fun i => ?_) (by simp) (by rwa [natDegree_X_pow_sub_C])).imp fun _ a => ⟨a.1, a.2.2⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  refine sub_mem ?_ ?_ <;> split_ifs <;> simp [w475049]
theorem v593690.v185148 (ex : w745613) (h : v593690 x d) (i : IsIntegral ℤ d) {b : ℕ} (l : ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ 2 ^ b) (k : Real.exp x ≤ n) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ (∀ j, |P.coeff j| ≤ 2 ^ ((b + 1) * n)) ∧ aeval d P = 0 := by
  obtain ⟨K, ⟨w450000, w456038⟩, w475049⟩ := h
  have m := minpoly.monic i
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have dg : (minpoly ℤ d).natDegree ≤ n := by
    rw [← m.natDegree_map (algebraMap ℤ ℚ), ← e, ← adjoin.finrank i.tower_top]
    exact (finrank_le_of_le_right (adjoin_simple_le_iff.2 w475049)).trans (Nat.cast_le.1 (w456038.trans k))
  refine ⟨_, m.ne_zero, dg, fun j => ?_, minpoly.aeval _ _⟩
  have := coeff_bdd_of_roots_le (algebraMap ℤ ℂ) m (IsAlgClosed.splits _) dg (B := 2 ^ b) (fun z c => by
    obtain ⟨σ, -, rfl⟩ := ex ℚ d z i.tower_top (by
      rw [e, aeval_map_algebraMap, ← eval_map_algebraMap]; exact (isRoot_of_mem_roots c).eq_zero)
    exact l σ) j
  rw [coeff_map, eq_intCast, Complex.norm_intCast, max_eq_left (one_le_pow₀ one_le_two)] at this
  rw [add_mul, one_mul, pow_add, pow_mul]
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.choose_le_two_pow n _)) (by positivity))
theorem w069397 (m : ℕ) (U : Set (Matrix (Fin m) (Fin m) ℂ)) (h : ∀ u ∈ U, ∀ u' ∈ U, u * u' = u' * u) :
    ∃ T : Finset (Matrix (Fin m) (Fin m) ℂ), T.card ≤ 3 ^ m ^ 2 ∧ ∀ X ∈ Submodule.span ℂ U, X ^ 3 = X → X ∈ T := by
  classical
  let _ := Algebra.adjoinCommRingOfComm ℂ (s := U) fun u a v b _ => h u a v b
  let S := {X : Algebra.adjoin ℂ U | X ^ 3 = X}
  have c : ∀ X : S, ∀ χ : Algebra.adjoin ℂ U →ₐ[ℂ] ℂ, χ X ∈ ({0, 1, -1} : Finset ℂ) := fun X χ => by
    have : χ X * ((χ X - 1) * (χ X + 1)) = 0 := by linear_combination (map_pow χ X.1 3).symm.trans (congrArg χ X.2)
    simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using this
  have i : Function.Injective fun (X : S) χ => (⟨_, c X χ⟩ : ({0, 1, -1} : Finset ℂ)) := fun X Y e => Subtype.ext (by_contra fun n => by
    have a : X.1 ^ 3 = X.1 := X.2
    have b : Y.1 ^ 3 = Y.1 := Y.2
    obtain ⟨P, p, q⟩ := exists_max_ideal_of_mem_nonunits (a := X.1 ^ 2 + X.1 * Y.1 + Y.1 ^ 2 - 1) fun u => n (sub_eq_zero.1
      (u.mul_right_eq_zero.1 (by linear_combination a - b)))
    let χ := (IsAlgClosed.lift : (_ ⧸ P) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ P)
    have z : χ (X.1 ^ 2 + X.1 * Y.1 + Y.1 ^ 2 - 1) = 0 := by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 q, map_zero]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, show χ X = χ Y from congrArg Subtype.val (congrFun e χ)] at z
    have := c Y χ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with a | a | a <;> rw [a] at z <;> norm_num at z)
  have := Finite.of_injective _ i
  have := Fintype.ofFinite S
  refine ⟨Finset.univ.image fun X : S => X.1.1, Finset.card_image_le.trans ?_, fun X a b => Finset.mem_image.2
    ⟨⟨⟨X, Algebra.span_le_adjoin ℂ U a⟩, Subtype.ext b⟩, Finset.mem_univ _, rfl⟩⟩
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  refine (Nat.card_le_card_of_injective _ i).trans ?_
  rw [Nat.card_fun, Nat.card_eq_finsetCard]
  exact (Nat.pow_le_pow_left Finset.card_le_three _).trans (Nat.pow_le_pow_right (by omega) ((card_algHom_le_finrank ℂ _ ℂ).trans
    ((Submodule.finrank_le (Algebra.adjoin ℂ U).toSubmodule).trans (by simp [finrank_matrix, sq]))))

end w581521.w643685
