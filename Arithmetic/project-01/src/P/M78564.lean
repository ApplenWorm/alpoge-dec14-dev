import P.M82975
set_option autoImplicit false

namespace w675311.D.w664026
open NumberField Module Height w341306 Matrix Set
section
variable {M : Type} [Field M] {X : ℝ} {a b : ℕ} {x y : M}
theorem w951349 (h : 2 ≤ X) (n : ℕ) : n ≤ X ^ n := le_trans (by exact_mod_cast n.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h n)
theorem mono (h : 2 ≤ X) (l : a ≤ b) (p : v489348 (X ^ a) x) : v489348 (X ^ b) x := ⟨p.1, fun ι => (p.2 ι).trans (pow_le_pow_right₀ (by linarith) l)⟩
theorem mul (p : v489348 (X ^ a) x) (q : v489348 (X ^ b) y) : v489348 (X ^ (a + b)) (x * y) :=
  ⟨p.1.mul q.1, fun ι => by rw [map_mul, norm_mul, pow_add]; exact mul_le_mul (p.2 ι) (q.2 ι) (norm_nonneg _) ((norm_nonneg _).trans (p.2 ι))⟩
theorem w857491 (p : v489348 (X ^ a) x) (n : ℕ) : v489348 (X ^ (a * n)) (x ^ n) := ⟨p.1.pow n, fun ι => by rw [map_pow, norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (p.2 ι) n⟩
theorem v284890 {n : ℕ} {Y : ℝ} (l : n ≤ Y) : v489348 Y (n : M) := ⟨isIntegral_natCast n, fun ι => by simpa using l⟩
theorem w466488 {ι : Type} [Fintype ι] [DecidableEq ι] (h : 2 ≤ X) {A : Matrix ι ι ℂ} (p : ∀ i j, ‖A i j‖ ≤ X ^ a) : ‖A.det‖ ≤ X ^ ((Fintype.card ι).factorial + a * Fintype.card ι) := by
  refine (det_le (abv := NormedField.toAbsoluteValue ℂ) p).trans ?_
  rw [nsmul_eq_mul, pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_right (w951349 h _) (by positivity)
theorem w557112 {n : ℕ} (h : 2 ≤ X) {A : Matrix (Fin n) (Fin n) M} (p : ∀ i j, v489348 (X ^ a) (A i j)) : v489348 (X ^ (n.factorial + a * n)) A.det :=
  ⟨.det fun i j => (p i j).1, fun ι => by simpa only [ι.map_det, Fintype.card_fin] using w466488 h (A := ι.mapMatrix A) fun i j => (p i j).2 ι⟩
theorem w972899 [NumberField M] (sh : w144199) (h : 2 ≤ X) (p : v489348 (X ^ a) x) (q : v489348 (X ^ a) y) : logHeight₁ (x / y) ≤ finrank ℚ M * (2 * a) * Real.log X := by
  have o : 1 ≤ X ^ a := one_le_pow₀ (by linarith)
  have := logHeight₁_mul_le x y⁻¹
  rw [logHeight₁_inv, ← div_eq_mul_inv] at this
  have u := (sh M x).2.1 _ o p
  have v := (sh M y).2.1 _ o q
  rw [Real.log_pow] at u v
  linarith
theorem v115716 [NumberField M] (sh : w144199) (h : 2 ≤ X) (l : logHeight₁ x ≤ a * Real.log X) : v074912 (X ^ a) x := by
  have e : Real.exp (logHeight₁ x) ≤ X ^ a := by rwa [← Real.log_pow, Real.le_log_iff_exp_le (by positivity)] at l
  exact ⟨(sh M x).1.1.imp fun _ p => ⟨p.1, p.2.1.trans e, p.2.2⟩, fun ι => ((sh M x).1.2 ι).trans e⟩
theorem w029846 {n : ℕ} (p : v074912 (X ^ a) x) (l : n ≤ X ^ b) (i : IsIntegral ℤ ((n : M) * x)) : v489348 (X ^ (b + a)) ((n : M) * x) :=
  ⟨i, fun ι => by rw [map_mul, norm_mul, pow_add]; exact mul_le_mul (by simpa using l) (p.2 ι) (norm_nonneg _) (n.cast_nonneg.trans l)⟩
end
theorem w684590 (sh : w144199) (n c r : ℕ) : ∃ e : ℕ, ∀ (M : Type) [Field M] [NumberField M] (X : ℝ) (η : Fin n → M) (γ : Fin n → ℚ), 2 ≤ X → finrank ℚ M ≤ r → Function.Injective η →
    (∀ s, v489348 (X ^ c) (η s)) → (∀ s, logHeight₁ (∑ k, (γ k : M) * η s ^ k.1) ≤ c * Real.log X) → ∀ k, logHeight₁ (γ k) ≤ e * Real.log X := by
  refine ⟨4 * (r * (2 * (c * n + (n.factorial + (c * n + c) * n)))), fun M _ _ X η γ h l i p q k => ?_⟩
  choose b w277002 w747348 w583709 using fun s => (v115716 sh h (q s)).1
  have B : ((∏ s, b s : ℕ) : ℝ) ≤ X ^ (c * n) := by
    rw [Nat.cast_prod, pow_mul]
    refine le_of_le_of_eq (b := ∏ _s : Fin n, X ^ c) ?_ (by simp)
    gcongr with s
    exact w747348 s
  have v : ∀ s t, v489348 (X ^ (c * n + c)) (vandermonde η s t) := fun s t => mono h (le_add_right (Nat.mul_le_mul_left c t.2.le)) (w857491 (p s) t)
  have := w972899 sh h (mono h (Nat.le_add_left _ _) (w557112 h (A := (vandermonde η).updateCol k (((∏ s, b s : ℕ) : M) • vandermonde η *ᵥ fun k => (γ k : M))) fun s t => by
    rw [updateCol_apply]
    split_ifs
    · rw [Pi.smul_apply, smul_eq_mul, show (vandermonde η *ᵥ fun k => (γ k : M)) s = ∑ k, (γ k : M) * η s ^ k.1 from by simp [mulVec, dotProduct, mul_comm]]
      refine w029846 (v115716 sh h (q s)) B ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), Nat.cast_mul, mul_assoc]
      exact (isIntegral_natCast _).mul (w583709 s)
    · exact v s t)) (mul (v284890 B) (w557112 h v))
  rw [← cramer_apply, map_smul, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 (Finset.prod_pos fun s _ => w277002 s).ne') (det_vandermonde_ne_zero_iff.2 i))] at this
  generalize c * n + (n.factorial + (c * n + c) * n) = a at this ⊢
  have s := ((sh ℚ (γ k)).2.2 M _).1.1 (v115716 sh h (a := r * (2 * a)) (this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right _ l) (Real.log_nonneg (by linarith)))))
  obtain ⟨d, d0, d1, d2⟩ := s.1
  have := w972899 sh h (w029846 s d1 d2) (mono h (Nat.le_add_left _ _) (v284890 d1))
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 d0.ne'), finrank_self] at this
  exact this.trans_eq (by push_cast; ring)
theorem w739387 {M : Type} [Field M] [NumberField M] {X : ℝ} {c r : ℕ} (h : 2 ≤ X) (l : finrank ℚ M ≤ r) {S : Set M} (t : Algebra.adjoin ℚ S = ⊤) (p : ∀ x ∈ S, v489348 (X ^ c) x) :
    Real.log |(discr M : ℝ)| ≤ ((r.factorial + c * r * r) * 2 : ℕ) * Real.log X := by
  classical
  let W : ℕ → Submodule ℚ M := fun m => Submodule.span ℚ {x | v489348 (X ^ (c * m)) x}
  have w097175 : Monotone W := fun a b l => Submodule.span_mono fun x => mono h (Nat.mul_le_mul_left c l)
  obtain ⟨m, lm, e⟩ : ∃ m ≤ r, W (m + 1) ≤ W m := by_contra fun n => by
    have : ∀ m ≤ r + 1, m ≤ finrank ℚ (W m) := fun m => m.rec (fun _ => zero_le) fun m ih q => (ih (by omega)).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (w097175 m.le_succ) fun z => n ⟨m, by omega, z⟩))
    have := (this _ le_rfl).trans ((Submodule.finrank_le _).trans l)
    omega
  have w504903 : ∀ x ∈ Algebra.adjoin ℚ S, ∀ w ∈ W m, w * x ∈ W m := fun x q => by
    induction q using Algebra.adjoin_induction with
    | mem x q => exact (Submodule.span_le (p := (W m).comap (LinearMap.mulRight ℚ x))).2 fun w z => e (Submodule.subset_span (mul z (p x q)))
    | algebraMap a => exact fun w z => by rw [mul_comm, ← Algebra.smul_def]; exact (W m).smul_mem a z
    | add x y _ _ u v => exact fun w z => mul_add w x y ▸ add_mem (u w z) (v w z)
    | mul x y _ _ u v => exact fun w z => mul_assoc w x y ▸ v _ (u w z)
  obtain ⟨T, s, sp, li⟩ := exists_linearIndependent ℚ {x : M | v489348 (X ^ (c * r)) x}
  let b₀ := Basis.mk li (by
    rw [Subtype.range_coe, sp]
    exact fun x _ => w097175 lm (by simpa using w504903 x (t.ge trivial) _ (w097175 zero_le (Submodule.subset_span (v284890 (n := 1) (by simp))))))
  obtain ⟨b, hb⟩ : ∃ b : Basis (Free.ChooseBasisIndex ℤ (𝓞 M)) ℚ M, ∀ i, v489348 (X ^ (c * r)) (b i) :=
    ⟨b₀.reindex (b₀.indexEquiv (integralBasis M)), fun i => by rw [Basis.reindex_apply, Basis.mk_apply]; exact s (Subtype.prop _)⟩
  obtain ⟨z, e1⟩ : ∃ z : ℤ, Algebra.discr ℚ b = (z ^ 2 * discr M : ℤ) := ⟨(of fun i j => (RingOfIntegers.basis M).repr ⟨b j, (hb j).1⟩ i).det, by
    conv_lhs => rw [← (integralBasis M).toMatrix_map_vecMul b, Algebra.discr_of_matrix_vecMul]
    rw [Int.cast_mul, Int.cast_pow, coe_discr, Int.cast_det]
    exact congrArg (det · ^ 2 * _) (Matrix.ext fun i j => integralBasis_repr_apply M ⟨b j, (hb j).1⟩ i)⟩
  have cd := (finrank_eq_card_basis b).symm
  have e2 := congrArg norm (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b (Fintype.equivOfCardEq (cd.trans (AlgHom.card ℚ M ℂ).symm)))
  have w617143 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs fun q => Algebra.discr_not_zero_of_basis ℚ b (by simp [e1, q])
  rw [e1, map_intCast, Complex.norm_intCast, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, norm_pow] at e2
  rw [← Real.log_pow, pow_mul]
  refine Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero M))) ((le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ w617143)).trans (e2.trans_le (pow_le_pow_left₀ (norm_nonneg _)
    ((w466488 h fun i j => (hb i).2 (AlgHom.toRingHom _)).trans (pow_le_pow_right₀ (by linarith) ?_)) 2)))
  rw [cd]
  exact add_le_add (Nat.factorial_le l) (Nat.mul_le_mul_left _ l)
open MvPolynomial in
theorem w455305 {ι : Type} (G : MvPolynomial ι ℤ) : ∀ᶠ c : ℕ in Filter.atTop, ∀ (X : ℝ) (x : ι → ℤ), 2 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) → |(eval x G : ℝ)| ≤ X ^ c := by
  suffices h : ∃ c : ℕ, ∀ (X : ℝ) (x : ι → ℤ), 2 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) → |(eval x G : ℝ)| ≤ X ^ c from
    h.elim fun c q => Filter.eventually_atTop.2 ⟨c, fun d l X x u v => (q X x u v).trans (pow_le_pow_right₀ (by linarith) l)⟩
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, fun X x h _ => by simpa using w951349 h a.natAbs⟩
  | add p q u v =>
    obtain ⟨a, u⟩ := u
    obtain ⟨b, v⟩ := v
    refine ⟨a + b + 1, fun X x h w => ?_⟩
    have o : 1 ≤ X := by linarith
    rw [map_add, Int.cast_add, pow_succ]
    nlinarith [abs_add_le (eval x p : ℝ) (eval x q), u X x h w, v X x h w, pow_le_pow_right₀ o (a.le_add_right b), pow_le_pow_right₀ o (b.le_add_left a), one_le_pow₀ (n := a + b) o]
  | mul_X p i u => exact u.elim fun a u => ⟨a + 1, fun X x h w => by
      rw [map_mul, eval_X, Int.cast_mul, abs_mul, pow_succ]
      exact mul_le_mul (u X x h w) (w i) (abs_nonneg _) (by positivity)⟩
open Polynomial
theorem v485831 {M : Type} [Field M] [NumberField M] {X : ℝ} {c : ℕ} (h : 2 ≤ X) {Q : ℤ[X]} (m : Q.Monic) (p : ∀ i < Q.natDegree, |(Q.coeff i : ℝ)| ≤ X ^ c) {x : M} (z : aeval x Q = 0) : v489348 (X ^ (c + 1)) x := by
  refine ⟨⟨Q, m, z⟩, fun ι => ?_⟩
  have m' := m.map (Int.castRingHom ℂ)
  have o : 1 ≤ X ^ c := one_le_pow₀ (by linarith)
  have := IsRoot.norm_lt_cauchyBound m'.ne_zero (a := ι x) (by
    rw [IsRoot, ← algebraMap_int_eq, eval_map_algebraMap]
    exact (aeval_algHom_apply ι.toIntAlgHom x Q).trans (by rw [z, map_zero]))
  rw [cauchyBound, m'.leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  obtain ⟨Y, hY⟩ : ∃ Y : NNReal, Y = X ^ c := ⟨⟨_, zero_le_one.trans o⟩, rfl⟩
  have := NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le (a := Y) fun i q => NNReal.coe_le_coe.1 (by simpa [Int.norm_eq_abs, hY] using p i (Finset.mem_range.1 q))) le_rfl))
  refine le_trans this ?_
  rw [NNReal.coe_add, hY, NNReal.coe_one, pow_succ]
  nlinarith
theorem w883369 {P : ℚ[X]} (s : P.Separable) {n : ℕ} (d : P.natDegree = n) : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (η : Fin n → M), finrank ℚ M ≤ n.factorial ∧ Function.Injective η ∧
    (∀ i, aeval (η i) P = 0) ∧ Algebra.adjoin ℚ (range η) = ⊤ := by
  classical
  have c := (card_rootSet_eq_natDegree s (SplittingField.splits P)).trans d
  have := Fact.mk (SplittingField.splits P)
  refine ⟨P.SplittingField, inferInstance, { to_finiteDimensional := IsSplittingField.finiteDimensional _ P }, Subtype.val ∘ (Fintype.equivFinOfCardEq c).symm, ?_,
    Subtype.val_injective.comp (Equiv.injective _), fun i => aeval_eq_zero_of_mem_rootSet (Subtype.prop _), ?_⟩
  · refine (Gal.card_of_separable s).ge.trans ((Nat.card_le_card_of_injective _ (Gal.galActionHom_injective P P.SplittingField)).trans_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, c]
  · rw [(Equiv.surjective _).range_comp, Subtype.range_coe]
    exact IsSplittingField.adjoin_rootSet _ P
theorem w375114 (sh : w144199) {q : ℕ} (n : ℕ) {Q : (MvPolynomial (Fin q) ℤ)[X]} (m : Q.Monic) (C : ℝ) : ∃ e : ℕ, ∀ (t : Fin q → ℤ) (P : ℚ[X]), P.Separable → P.natDegree = n →
    P ∣ (Q.map (MvPolynomial.eval t)).map (algebraMap ℤ ℚ) → ∀ γ : Fin n → ℚ, (∀ (M : Type) [Field M] [NumberField M] (η : M), finrank ℚ M ≤ n.factorial → aeval η P = 0 →
      logHeight₁ (∑ k, (γ k : M) * η ^ k.1) ≤ C * (1 + Real.log |(discr M : ℝ)| + ∑ j, logHeight₁ (t j : M))) → ∀ k, logHeight₁ (γ k) ≤ e * (1 + ∑ j, logHeight₁ (t j : ℚ)) := by
  obtain ⟨c, hc⟩ := ((Filter.eventually_all_finset (Finset.range Q.natDegree)).2 fun i _ => w455305 (Q.coeff i)).exists
  obtain ⟨e, he⟩ := w684590 sh n (c + 1 + ⌈C⌉₊ * (1 + (n.factorial.factorial + (c + 1) * n.factorial * n.factorial) * 2 + q * n.factorial)) n.factorial
  refine ⟨e, fun t P s d v γ h => ?_⟩
  obtain ⟨M, _, _, η, l, i, z, g⟩ := w883369 s d
  have s0 : ∀ j, logHeight₁ (t j : ℚ) ≤ ∑ j, logHeight₁ (t j : ℚ) := fun j => Finset.single_le_sum (f := fun j => logHeight₁ (t j : ℚ)) (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ j)
  have s1 : 0 ≤ ∑ j, logHeight₁ (t j : ℚ) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  generalize ∑ j, logHeight₁ (t j : ℚ) = S at s0 s1 ⊢
  have w838305 : 2 ≤ Real.exp (1 + S) := le_trans (by linarith) (Real.add_one_le_exp _)
  have ht : ∀ j, |(t j : ℝ)| ≤ Real.exp (1 + S) := fun j => le_trans (by simpa using (sh ℚ (t j)).1.2 (Rat.castHom ℂ)) (Real.exp_le_exp.2 (by linarith [s0 j]))
  have hη := fun a => v485831 w838305 (m.map (MvPolynomial.eval t)) (fun k u => by rw [coeff_map]; exact hc k (by rwa [Finset.mem_range, ← m.natDegree_map (MvPolynomial.eval t)]) _ t w838305 ht)
    ((aeval_map_algebraMap ℚ _ _).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero v (z a)))
  have D := w739387 w838305 l g (forall_mem_range.2 hη)
  have T : ∑ j, logHeight₁ (t j : M) ≤ q * (n.factorial * (1 + S)) := (Finset.sum_le_sum (g := fun _ => n.factorial * (1 + S)) fun j _ => ((sh M (t j)).2.1 (Real.exp (1 + S)) (by linarith) ⟨isIntegral_intCast _, fun ι => by simpa using ht j⟩).trans
    (by rw [Real.log_exp]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by linarith))).trans_eq (by simp)
  have := he M _ η γ w838305 l i (fun a => mono w838305 (Nat.le_add_right _ _) (hη a)) fun a => (h M _ l (z a)).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil C) (add_nonneg (add_nonneg zero_le_one
    (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _))).trans (by
      rw [Real.log_exp] at D ⊢
      generalize (n.factorial.factorial + (c + 1) * n.factorial * n.factorial) * 2 = u at D ⊢
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_add_of_nonneg_right s1 : (1 : ℝ) ≤ _) D) T) (Nat.cast_nonneg (α := ℝ) ⌈C⌉₊), mul_nonneg (Nat.cast_nonneg (α := ℝ) c) s1]))
  rwa [Real.log_exp] at this
theorem v383748 (K : Type) [Field K] [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ (q : ℕ) (t : Fin q → K) (θ : K) (P W : (MvPolynomial (Fin q) ℚ)[X]) (Q : (MvPolynomial (Fin q) ℤ)[X])
    (h : MvPolynomial (Fin q) ℚ) (j : FractionRing (MvPolynomial (Fin q) ℚ) →+* K), IsTranscendenceBasis ℚ t ∧ IntermediateField.adjoin ℚ (insert θ (range t)) = ⊤ ∧ P.Monic ∧ Irreducible P ∧
      P.eval₂ (MvPolynomial.aeval t : _ →ₐ[ℚ] K).toRingHom θ = 0 ∧ Q.Monic ∧ P ∣ Q.map (MvPolynomial.map (algebraMap ℤ ℚ)) ∧ h ≠ 0 ∧ P ∣ derivative P * W - C h ∧
      (∀ a : MvPolynomial (Fin q) ℚ, j (algebraMap _ _ a) = MvPolynomial.aeval t a) ∧ ∀ σ, ∃ c : Fin P.natDegree → _, σ = ∑ k, j (c k) * θ ^ k.1 := by
  have := IntermediateField.fg_top_iff.1 fg
  obtain ⟨s, tb⟩ := exists_finset_isTranscendenceBasis ℚ K
  replace tb := tb.comp_equiv s.equivFin.symm
  generalize Subtype.val ∘ s.equivFin.symm = t at tb
  let _ := (MvPolynomial.aeval t : _ →ₐ[ℚ] K).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin s.card) ℚ) K).2 tb.1
  let _ := FractionRing.liftAlgebra (MvPolynomial (Fin s.card) ℚ) K
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hz := ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).2 tb).isAlgebraic
  have am : ∀ a : MvPolynomial (Fin s.card) ℤ, algebraMap _ K (MvPolynomial.map (algebraMap ℤ ℚ) a) = MvPolynomial.aeval t a := fun a => MvPolynomial.aeval_map_algebraMap ℚ t a
  have w583643 : ∀ x : K, ∃ (y : MvPolynomial (Fin s.card) ℚ) (Q : (MvPolynomial (Fin s.card) ℤ)[X]), y ≠ 0 ∧ Q.Monic ∧ aeval (y • x) (Q.map (MvPolynomial.map (algebraMap ℤ ℚ))) = 0 := fun x => by
    obtain ⟨y, w253539, Q, m, z⟩ := (hz.isAlgebraic x).exists_integral_multiple
    let e := ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).2 tb).1.aevalEquiv
    have ae : ∀ a, algebraMap _ K (MvPolynomial.map (algebraMap ℤ ℚ) (e.symm a)) = algebraMap _ K a := fun a => by
      rw [am, ← ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).2 tb).1.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    refine ⟨_, Q.map e.symm.toRingHom, fun q => w253539 (Subtype.ext ((ae y).symm.trans ((congrArg _ q).trans (map_zero _)))), m.map _, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map, Algebra.smul_def, ae, show RingHom.comp _ _ = _ from RingHom.ext ae]
    exact z
  have : Algebra.IsAlgebraic (MvPolynomial (Fin s.card) ℚ) K := ⟨fun x => let ⟨_, _, a, b, c⟩ := w583643 x; (IsIntegral.isAlgebraic ⟨_, b.map _, c⟩).of_smul (mem_nonZeroDivisors_of_ne_zero a)⟩
  have := IsScalarTower.of_algHom (MvPolynomial.aeval t : _ →ₐ[ℚ] K)
  have := Algebra.EssFiniteType.of_comp ℚ (MvPolynomial (Fin s.card) ℚ) K
  have := Algebra.IsAlgebraic.extendScalars (A := K) (IsFractionRing.injective (MvPolynomial (Fin s.card) ℚ) (FractionRing (MvPolynomial (Fin s.card) ℚ)))
  have := Algebra.EssFiniteType.of_comp (MvPolynomial (Fin s.card) ℚ) (FractionRing (MvPolynomial (Fin s.card) ℚ)) K
  have : Module.Finite (FractionRing (MvPolynomial (Fin s.card) ℚ)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨x, hx⟩ := Field.exists_primitive_element (FractionRing (MvPolynomial (Fin s.card) ℚ)) K
  obtain ⟨y, Q, w253539, m, z⟩ := w583643 x
  replace hx : IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s.card) ℚ)) {y • x} = ⊤ := eq_top_iff.2 (hx.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (by
    have := IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self (FractionRing (MvPolynomial (Fin s.card) ℚ)) (y • x)) (x := (algebraMap _ _ y)⁻¹)
    rwa [← algebraMap_smul (FractionRing (MvPolynomial (Fin s.card) ℚ)) y x, inv_smul_smul₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 w253539), algebraMap_smul] at this)))
  generalize y • x = θ at z hx
  have i : IsIntegral (MvPolynomial (Fin s.card) ℚ) θ := ⟨_, m.map _, z⟩
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing (MvPolynomial (Fin s.card) ℚ)) i
  have d := (Algebra.IsSeparable.isSeparable (FractionRing (MvPolynomial (Fin s.card) ℚ)) θ).aeval_derivative_ne_zero (minpoly.aeval _ θ)
  rw [e, derivative_map, aeval_map_algebraMap] at d
  obtain ⟨w, w383109, h, h0, w766643⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin s.card) ℚ) _).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero d)
  obtain ⟨W, rfl⟩ := Algebra.adjoin_le (S := (aeval θ).range) (singleton_subset_iff.2 ⟨_, rfl⟩) w383109
  have ja := fun a => (IsScalarTower.algebraMap_apply (MvPolynomial (Fin s.card) ℚ) (FractionRing (MvPolynomial (Fin s.card) ℚ)) K a).symm
  have ex : ∀ σ, ∃ c : Fin (minpoly (MvPolynomial (Fin s.card) ℚ) θ).natDegree → FractionRing (MvPolynomial (Fin s.card) ℚ), σ = ∑ k, algebraMap _ K (c k) * θ ^ k.1 := fun σ => by
    have := (i.tower_top (A := FractionRing (MvPolynomial (Fin s.card) ℚ))).mem_span_pow (y := σ) (((Algebra.adjoin_singleton_eq_range_aeval _ θ).le
      ((IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ)).le (hx.ge trivial))).imp fun _ => Eq.symm)
    rw [e, (minpoly.monic i).natDegree_map] at this
    exact ((Submodule.mem_span_range_iff_exists_fun _).1 this).imp fun c q => by simp only [← q, Algebra.smul_def]
  refine ⟨_, t, θ, _, W, Q, h, _, tb, eq_top_iff.2 fun σ _ => ?_, minpoly.monic i, minpoly.irreducible i, minpoly.aeval _ θ, m, minpoly.isIntegrallyClosed_dvd i z, h0,
    minpoly.isIntegrallyClosed_dvd i (by rw [map_sub, map_mul, aeval_C]; exact sub_eq_zero.2 w766643), ja, ex⟩
  obtain ⟨c, rfl⟩ := ex σ
  refine sum_mem fun k _ => mul_mem (IntermediateField.adjoin.mono ℚ _ _ (subset_insert _ _) ?_) (pow_mem (IntermediateField.subset_adjoin ℚ _ (mem_insert _ _)) _)
  obtain ⟨a, b, -, q⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin s.card) ℚ) (c k)
  exact (IntermediateField.mem_adjoin_range_iff ℚ t _).2 ⟨a, b, by rw [← q, map_div₀, ja, ja]; rfl⟩
theorem v709014 {R : Type} [CommRing R] {P W : R[X]} {h : R} (d : P ∣ derivative P * W - C h) (φ : R →+* ℚ) (n : φ h ≠ 0) : (P.map φ).Separable := by
  obtain ⟨U, e⟩ := map_dvd φ d
  rw [Polynomial.map_sub, Polynomial.map_mul, map_C, ← derivative_map] at e
  exact ⟨- C (φ h)⁻¹ * U, C (φ h)⁻¹ * W.map φ, by rw [← C_1, ← inv_mul_cancel₀ n, C_mul]; linear_combination C (φ h)⁻¹ * e⟩
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subring K} {φ : A →+* F} {v : K → F} (e : ∀ u : A, v u = φ u) (p : ∀ a, a ∈ A ∨ a⁻¹ ∈ A ∧ v a⁻¹ = 0)
include e p
theorem v343061 (r : ℚ) : algebraMap ℚ K r ∈ A := by
  rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv]
  refine mul_mem (intCast_mem A _) ((p _).resolve_right fun q => r.den_nz (Nat.cast_eq_zero (R := F).1 ?_))
  rw [← map_natCast φ, ← e, ← q.2, inv_inv, SubringClass.coe_natCast]
theorem val {q n : ℕ} {t : Fin q → K} {t₀ : Fin q → ℚ} (ht : ∀ i, t i ∈ A ∧ v (t i) = t₀ i) {θ σ : K} (m : θ ∈ A) {a : Fin n → MvPolynomial (Fin q) ℚ} {b : MvPolynomial (Fin q) ℚ} {c : Fin n → K}
    (w277002 : MvPolynomial.eval t₀ b ≠ 0) (h : ∀ k, c k * MvPolynomial.aeval t b = MvPolynomial.aeval t (a k)) (s : σ = ∑ k, c k * θ ^ k.1) :
    σ ∈ A ∧ v σ = ∑ k, ((MvPolynomial.eval t₀ (a k) / MvPolynomial.eval t₀ b : ℚ) : F) * v θ ^ k.1 := by
  let ρ := (algebraMap ℚ K).codRestrict A (v343061 e p)
  obtain ⟨ψ, h1, h2⟩ : ∃ ψ : MvPolynomial (Fin q) ℚ → A, (∀ f, (ψ f : K) = MvPolynomial.aeval t f) ∧ ∀ f, φ (ψ f) = (MvPolynomial.eval t₀ f : ℚ) := ⟨MvPolynomial.eval₂Hom ρ fun i => ⟨t i, (ht i).1⟩,
    DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := A.subtype.comp (MvPolynomial.eval₂Hom ρ fun i => ⟨t i, (ht i).1⟩)) (g := (MvPolynomial.aeval t : _ →ₐ[ℚ] K).toRingHom) (fun r => by simp [ρ]) fun i => by simp),
    DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := φ.comp (MvPolynomial.eval₂Hom ρ fun i => ⟨t i, (ht i).1⟩)) (g := (Rat.castHom F).comp (MvPolynomial.eval t₀))
      (fun r => by simp) fun i => by simp [← e, ht])⟩
  have n0 : φ (ψ b) ≠ 0 := by rw [h2]; exact Rat.cast_ne_zero.2 w277002
  have n1 : (ψ b : K) ≠ 0 := fun z => n0 (by rw [show ψ b = 0 from Subtype.ext z, map_zero])
  have i : (ψ b : K)⁻¹ ∈ A := (p _).resolve_right fun z => n0 (by rw [← e, ← z.2, inv_inv])
  have w136914 : φ ⟨_, i⟩ = (φ (ψ b))⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_one φ]; exact congrArg φ (Subtype.ext (inv_mul_cancel₀ n1)))
  have w : σ = (∑ k, ψ (a k) * ⟨_, i⟩ * ⟨θ, m⟩ ^ k.1 : A) := by
    rw [s, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * _) ((eq_mul_inv_iff_mul_eq₀ n1).2 (by rw [h1, h1, h]))
  rw [w, e, e ⟨θ, m⟩]
  exact ⟨Subtype.prop _, by simp only [map_sum, map_mul, map_pow, w136914, h2, Rat.cast_div, div_eq_mul_inv, Rat.cast_mul, Rat.cast_inv]⟩
end w675311.D.w664026
