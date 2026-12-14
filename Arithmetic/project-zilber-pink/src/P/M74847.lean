import P.M07519

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w664428
open MvPolynomial Set
open w810138.F (w348426 w810372 w071643 v575289)
variable {κ : Type} {w c : ℕ}
theorem w152799 (K : Subfield ℂ) (t : Fin w → ℂ) (y : ℂ) (h : AlgebraicIndependent K t → ∃ m : Polynomial ℂ, m ≠ 0 ∧ m.natDegree ≤ c ∧
    m.eval y = 0 ∧ ∀ l, m.coeff l ∈ IntermediateField.adjoin K (range t)) :
    ∃ G : MvPolynomial (Fin (w + 1)) K, G ≠ 0 ∧ G.degreeOf 0 ≤ c ∧ aeval (Fin.cons y t : Fin (w + 1) → ℂ) G = 0 := by
  obtain ⟨p, p0, p1, p2⟩ : ∃ p : Polynomial (MvPolynomial (Fin w) K), p ≠ 0 ∧ p.natDegree ≤ c ∧ p.eval₂ (aeval t).toRingHom y = 0 := by
    by_cases i : AlgebraicIndependent K t
    · obtain ⟨m, m0, m1, w066881, w894543⟩ := h i
      have : ∀ l, ∃ r s : MvPolynomial (Fin w) K, aeval t s ≠ 0 ∧ aeval t r = aeval t s * m.coeff l := fun l => by
        obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff K t _).1 (w894543 l)
        by_cases z : aeval t s = 0
        exacts [⟨0, 1, by simp, by simp [e, z]⟩, ⟨r, s, z, by rw [e, mul_div_cancel₀ _ z]⟩]
      choose r s s0 e using this
      have d : ∏ l ∈ m.support, aeval t (s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => s0 l
      obtain ⟨p, w087246, w105579⟩ := Polynomial.exists_degree_eq_of_mem_lifts (f := (aeval t : MvPolynomial (Fin w) K →ₐ[K] ℂ).toRingHom)
        (p := .C (∏ l ∈ m.support, aeval t (s l)) * m) ((Polynomial.lifts_iff_coeff_lifts _).2 fun l => by
          rw [Polynomial.coeff_C_mul]
          by_cases u : l ∈ m.support
          · exact ⟨(∏ k ∈ m.support.erase l, s k) * r l, by rw [← Finset.prod_erase_mul _ _ u, mul_assoc, ← e]; simp⟩
          · exact ⟨0, by simp [Polynomial.notMem_support_iff.1 u]⟩)
      exact ⟨p, fun z => mul_ne_zero (Polynomial.C_ne_zero.2 d) m0 (by rw [← w087246, z, Polynomial.map_zero]),
        (Polynomial.natDegree_eq_of_degree_eq w105579).trans_le ((Polynomial.natDegree_C_mul_le _ _).trans m1), by
        rw [Polynomial.eval₂_eq_eval_map, w087246, Polynomial.eval_mul, w066881, mul_zero]⟩
    · obtain ⟨a, u, v⟩ := by simpa only [algebraicIndependent_iff, not_forall] using i
      exact ⟨.C a, Polynomial.C_ne_zero.2 v, by simp, by rw [Polynomial.eval₂_C]; exact u⟩
  obtain ⟨G, rfl⟩ := (finSuccEquiv K w).surjective p
  refine ⟨G, fun z => p0 (by rw [z, map_zero]), natDegree_finSuccEquiv G ▸ p1, Eq.trans ?_ p2⟩
  refine RingHom.congr_fun (ringHom_ext (f := (aeval (Fin.cons y t : Fin (w + 1) → ℂ)).toRingHom)
    (g := (Polynomial.eval₂RingHom (aeval t).toRingHom y).comp (finSuccEquiv K w).toRingEquiv.toRingHom) (fun a => ?_) fun i => ?_) G
  · simp [finSuccEquiv_apply]
  · refine i.cases ?_ fun i => ?_ <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
variable [Fintype κ] (w456038 : v575289) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {j : Fin w → κ} (i : w810372 P j)
include w456038 p i
theorem w839619 (h : ∀ y : Fin (w + 1) → κ, ∃ G, G ≠ 0 ∧ G.degreeOf 0 ≤ c ∧ rename y G ∈ P) (k : κ) :
    ∃ F, F ≠ 0 ∧ F.totalDegree ≤ (w + 1) * c ∧ rename (Fin.cons k j : Fin (w + 1) → κ) F ∈ P := by
  obtain ⟨Q, q, e⟩ : ∃ Q : Ideal (MvPolynomial (Fin (w + 1)) ℂ), Q.IsPrime ∧ ∀ G, G ∈ Q ↔ rename (Fin.cons k j : Fin (w + 1) → κ) G ∈ P :=
    ⟨_, Ideal.comap_isPrime (rename (Fin.cons k j : Fin (w + 1) → κ)) P, fun _ => Ideal.mem_comap⟩
  have g : ∀ l, ∃ G ∈ Q, G ≠ 0 ∧ G.degreeOf l ≤ c := fun l => by
    obtain ⟨G, w586492, g1, g2⟩ := h (Fin.cons k j ∘ Equiv.swap 0 l)
    refine ⟨rename (Equiv.swap 0 l) G, (e _).2 (by rwa [rename_rename]), (map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).2 w586492, ?_⟩
    rwa [← degreeOf_rename_of_injective (Equiv.swap 0 l).injective, Equiv.swap_apply_left] at g1
  obtain ⟨F, f1, f2⟩ := q.exists_mem_prime_of_ne_bot fun z => (g 0).elim fun G u => u.2.1 (z.le u.1)
  have s := (Ideal.span_singleton_prime f2.ne_zero).2 f2
  have e' : Ideal.span {F} = Q := by_contra fun n => by
    have a1 := (w456038 _ _ s).2.2.1 Q q (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2 f1) n)
    have a2 := (w456038 _ _ Ideal.isPrime_bot).2.2.1 _ s (bot_lt_iff_ne_bot.2 (mt Ideal.span_singleton_eq_bot.1 f2.ne_zero))
    have a3 := (w456038 (Fin (w + 1)) _ Ideal.isPrime_bot).2.1
    have w560602 := ((w456038 _ _ q).1 w).2 ⟨Fin.succ, fun R u => i R (by have := (e _).1 u; rwa [rename_rename] at this)⟩
    rw [Fintype.card_fin] at a3
    omega
  refine ⟨F, f2.ne_zero, Finset.sup_le fun m u => ?_, (e F).1 f1⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  refine (Finset.sum_le_card_nsmul _ _ c fun l _ => (monomial_le_degreeOf l u).trans ?_).trans_eq (by simp)
  obtain ⟨G, u, w586492, g1⟩ := g l
  obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.1 (e'.ge u)
  rw [degreeOf_mul_eq f2.ne_zero (right_ne_zero_of_mul w586492)] at g1
  omega
omit w456038 p i [Fintype κ]
theorem w793289 (K : Subfield ℂ) (x : κ → ℂ) (h : ∀ j : Fin w → κ, AlgebraicIndependent K (x ∘ j) → ∃ L : IntermediateField
    (IntermediateField.adjoin K (range (x ∘ j))).toSubfield ℂ, FiniteDimensional (IntermediateField.adjoin K (range (x ∘ j))).toSubfield L ∧
      Module.finrank (IntermediateField.adjoin K (range (x ∘ j))).toSubfield L ≤ c ∧ ∀ k, x k ∈ L) (y : Fin (w + 1) → κ) :
    ∃ G, G ≠ 0 ∧ G.degreeOf 0 ≤ c ∧ rename y G ∈ w071643 K x := by
  obtain ⟨G, w586492, g1, g2⟩ := w152799 (c := c) K (x ∘ Fin.tail y) (x (y 0)) fun i => by
    obtain ⟨L, _, l, m⟩ := h _ i
    generalize hE : (IntermediateField.adjoin K (range (x ∘ Fin.tail y))) = E at L l m
    have a := (IsIntegral.of_finite E.toSubfield (⟨_, m (y 0)⟩ : L))
    exact ⟨(minpoly E.toSubfield (⟨_, m (y 0)⟩ : L)).map (algebraMap _ ℂ), Polynomial.map_ne_zero (minpoly.ne_zero a),
      Polynomial.natDegree_map_le.trans ((minpoly.natDegree_le _).trans l), by
      rw [Polynomial.eval_map_algebraMap, IntermediateField.minpoly_eq, minpoly.aeval], fun n => by
      rw [Polynomial.coeff_map]; exact Subtype.prop _⟩
  refine ⟨map (algebraMap K ℂ) G, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 w586492, le_trans (degreeOf_le_iff.2
    fun m u => monomial_le_degreeOf 0 (support_map_subset _ _ u)) g1, Ideal.subset_span ⟨fun m => ?_, ?_⟩⟩
  · rw [← map_rename, coeff_map]; exact Subtype.prop _
  · rw [eval_rename, eval_map, ← g2, aeval_def]
    exact congrArg (eval₂ _ · G) (funext fun l => l.cases rfl fun _ => rfl)
theorem v179057 (K : Subfield ℂ) [Countable K] (t : Fin w → ℂ) : Countable (IntermediateField.adjoin K (range t)).toSubfield ∧
    K ≤ (IntermediateField.adjoin K (range t)).toSubfield ∧ ∀ i, t i ∈ (IntermediateField.adjoin K (range t)).toSubfield :=
  ⟨Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.mk_le_aleph0_iff.2
    ((countable_range _).union (countable_range _)).to_subtype) le_rfl)), fun y u => (IntermediateField.adjoin K (range t)).algebraMap_mem ⟨y, u⟩,
    fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
theorem w062119 {x y x' y' : κ → ℂ} : w810138.w478944 x x' → w810138.w478944 x' y' → w810138.w478944 y y' → w810138.w478944 x y := by
  rintro ⟨a, a0, rfl⟩ ⟨b, w277002, rfl⟩ ⟨c, c0, e⟩
  exact ⟨c⁻¹ * (b * a), mul_ne_zero (inv_ne_zero c0) (mul_ne_zero w277002 a0), by rw [mul_smul, mul_smul, e, inv_smul_smul₀ c0]⟩
theorem w849590 {x y : κ → ℂ} {σ : ℂ ≃+* ℂ} {c₀} (h : w810138.w478944 (fun i => σ (x i)) y) (u : x c₀ ≠ 0) :
    y c₀ ≠ 0 ∧ ∀ k, y k / y c₀ = σ (x k / x c₀) := by
  obtain ⟨a, a0, rfl⟩ := h
  exact ⟨mul_ne_zero a0 ((map_ne_zero σ).2 u), fun k => (mul_div_mul_left _ _ a0).trans (map_div₀ σ _ _).symm⟩
end w581521.v405338.w664428
