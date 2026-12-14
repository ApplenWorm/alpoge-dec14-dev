import Mathlib
set_option autoImplicit false

namespace w858682.w338377
open MvPolynomial Set NumberField TensorProduct
open Module (finrank)
variable {L Ω E τ κ Λ : Type}
theorem hom {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) {c : κ → A} {d : Λ → A} {c' d'}
    (P : MvPolynomial (κ ⊕ Λ) ℤ) (h : ∀ l, φ (c l) = c' l) (h' : ∀ l, φ (d l) = d' l) : φ (aeval (Sum.elim c d) P) = aeval (Sum.elim c' d') P := by
  induction P using MvPolynomial.induction_on with
  | mul_X p i a => cases i <;> simp [*]
  | _ => simp [*]
noncomputable def w582664 (S : τ → κ) (P : MvPolynomial (κ ⊕ Λ) ℤ) (W : MvPolynomial (Option (τ ⊕ Λ)) ℤ) : MvPolynomial (κ ⊕ Λ) ℤ :=
  aeval (fun o : Option _ => o.elim P (X ∘ Sum.map S id)) W
theorem w695394 {A : Type} [CommRing A] (x : κ → A) (u : Λ → A) (S : τ → κ) (P W) : aeval (Sum.elim x u) (w582664 S P W) =
    aeval (fun o : Option _ => o.elim (aeval (Sum.elim x u) P) (Sum.elim (x ∘ S) u)) W := by
  rw [w582664, ← AlgHom.comp_apply, comp_aeval]
  exact congrArg (aeval · W) (funext (by rintro (_ | _ | _) <;> simp))
variable [Field L] [Field Ω] [Field E]
theorem val {R : Type} [CommRing R] (e : R →+* L) (p : Ideal R) [p.IsPrime] (h : ∀ r, e r = 0 → r ∈ p) :
    ∃ O : ValuationSubring L, ∀ r, O.valuation (e r) ≤ 1 ∧ (O.valuation (e r) < 1 ↔ r ∈ p) := by
  have u : ∀ y : p.primeCompl, IsUnit (e y) := fun y => Ne.isUnit (mt (h y) y.2)
  obtain ⟨O, m, l⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime p) u)
  refine ⟨O, fun r => ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime p) u]
  have a := (O.valuation_le_one_iff _).2 (m (algebraMap R _ r))
  refine ⟨a, a.lt_iff_ne.trans (not_iff_comm.1 ?_)⟩
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p r).symm.trans
    (isUnit_map_iff ((IsLocalization.lift u).codRestrict O.toSubring m) _).symm).trans (O.valuation_eq_one_iff ⟨_, m _⟩)
theorem v485831 [CharZero L] [CharZero Ω] {y : τ → L} {w : κ → L} {lm : Λ → L} (hw : ∀ l, IsAlgebraic (Algebra.adjoin ℤ (range y)) (w l))
    (P : MvPolynomial (κ ⊕ Λ) ℤ) (lam : Λ → ℚ) {a : Ω} {t : τ → Ω} (i : AlgebraicIndependent ℤ t) (h : ∀ Q : MvPolynomial (Option (τ ⊕ Λ)) ℤ,
      aeval (fun o : Option _ => o.elim (aeval (Sum.elim w lm) P) (Sum.elim y lm)) Q = 0 →
      aeval (fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω))) Q = 0) :
    a = 0 ↔ aeval (Sum.elim w fun l => (lam l : L)) P = 0 := by
  have := RingHom.ker_isPrime (aeval (R := ℤ) fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω)))
  obtain ⟨O, H⟩ := val (aeval (R := ℤ) fun o : Option _ => o.elim (aeval (Sum.elim w lm) P) (Sum.elim y lm)).toRingHom (RingHom.ker _) h
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at H
  have u : ∀ d : Algebra.adjoin ℤ (range y), O.valuation d ≤ 1 ∧ (O.valuation d < 1 → d = 0) := fun ⟨d, m⟩ => by
    rw [Algebra.adjoin_range_eq_range_aeval] at m
    obtain ⟨q, rfl⟩ := m
    have := H (rename (some ∘ .inl) q)
    rw [aeval_rename, aeval_rename] at this
    exact ⟨this.1, fun l => Subtype.ext ((congrArg (aeval y) (algebraicIndependent_iff.1 i q (this.2.1 l))).trans (map_zero _))⟩
  have m : ∀ b, IsAlgebraic (Algebra.adjoin ℤ (range y)) b → O.valuation b ≤ 1 := fun b c => by
    obtain ⟨d, o, c⟩ := c.exists_integral_multiple
    obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (c.map_of_comp_eq (T := O) ((algebraMap _ L).codRestrict O fun d =>
      (O.valuation_le_one_iff _).1 (u d).1) (RingHom.id L) rfl)
    have := O.valuation_le_one z
    rwa [show (z : L) = d * b from e, map_mul, (u d).1.eq_of_not_lt (mt (u d).2 o), one_mul] at this
  have q : ∀ x : ℚ, IsAlgebraic (Algebra.adjoin ℤ (range y)) (x : L) := fun x => by
    rw [Rat.cast_def, div_eq_mul_inv]; exact (isAlgebraic_intCast _).mul (isAlgebraic_natCast _).inv
  have c : ∀ P : MvPolynomial (κ ⊕ Λ) ℤ, IsAlgebraic (Algebra.adjoin ℤ (range y)) (aeval (Sum.elim w fun l => (lam l : L)) P) ∧
      O.valuation (aeval (Sum.elim w lm) P - aeval (Sum.elim w fun l => (lam l : L)) P) < 1 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simpa using isAlgebraic_intCast a
    | add p q a b => exact by rw [map_add, map_add, add_sub_add_comm]; exact ⟨a.1.add b.1, Valuation.map_add_lt _ a.2 b.2⟩
    | mul_X p s a =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      obtain l | l := s
      · exact ⟨a.1.mul (hw l), by rw [Sum.elim_inl, Sum.elim_inl, ← sub_mul, map_mul]; exact mul_lt_one_of_lt_of_le a.2 (m _ (hw l))⟩
      refine ⟨a.1.mul (q _), ?_⟩
      have d : ((lam l).den : L) ≠ 0 := by simp
      have k := (H (C ((lam l).den : ℤ) * X (some (.inr l)) - C (lam l).num)).2.2 (by simp [Rat.cast_def, mul_div_cancel₀])
      have k' := mul_lt_one_of_lt_of_le k (m _ (isAlgebraic_natCast (lam l).den).inv)
      rw [← map_mul, show _ * _ = lm l - lam l by simp [Rat.cast_def]; field_simp] at k'
      rw [Sum.elim_inr, Sum.elim_inr, show ∀ x x' z z' : L, x * z - x' * z' = (x - x') * z + (z - z') * x' by intros; ring]
      refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
      exacts [mul_lt_one_of_lt_of_le a.2 (by simpa using (H (X (some (.inr l)))).1), mul_lt_one_of_lt_of_le k' (m _ a.1)]
  obtain ⟨b, c⟩ := c P
  have k := (H (X none)).2
  rw [aeval_X, aeval_X] at k
  refine k.symm.trans ⟨fun l => by_contra fun n => ?_, fun z => by rwa [z, sub_zero] at c⟩
  have := mul_lt_one_of_lt_of_le (Valuation.map_sub_lt _ l c) (m _ b.inv)
  simp [n] at this
theorem w179504 [CharZero E] {A : Type} [CommRing A] (ι : A →+* L) (i : Function.Injective ι) (π : A →+* Ω) (j : E →+* Ω) (v : κ → A) {w x}
    (hw : ∀ l, ι (v l) = w l) (hx : ∀ l, π (v l) = x l) {mu : Λ → E} {P : MvPolynomial (κ ⊕ Λ) ℤ}
    (h : ∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (j : E →+* Ω), aeval (Sum.elim (φ ∘ w) (j ∘ mu)) P = 0) : aeval (Sum.elim x (j ∘ mu)) P = 0 := by
  let b : A ⊗[ℤ] E := aeval (Sum.elim (fun l => v l ⊗ₜ 1) fun l => 1 ⊗ₜ mu l) P
  let f := Algebra.TensorProduct.map ι.toIntAlgHom (AlgHom.id ℤ E)
  obtain ⟨n, e⟩ : IsNilpotent (f b) := nilpotent_iff_mem_prime.2 fun J _ => by
    obtain ⟨K, _, g, k⟩ : ∃ (K : Type) (_ : Field K) (g : L ⊗[ℤ] E →+* K), ∀ x, g x = 0 → x ∈ J :=
      ⟨J.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero.1⟩
    exact k _ ((hom (g.comp f.toRingHom) P (by simp [f, hw]) (by simp [f])).trans
      (h _ (g.comp Algebra.TensorProduct.includeLeftRingHom) (g.comp Algebra.TensorProduct.includeRight.toRingHom)))
  have z : b ^ n = 0 := Module.Flat.rTensor_preserves_injective_linearMap (M := E) ι.toIntAlgHom.toLinearMap i
    (show f _ = f 0 by rw [map_pow, e, map_zero])
  let k := Algebra.TensorProduct.productMap π.toIntAlgHom j.toIntAlgHom
  exact (hom k.toRingHom P (by simp [k, hx]) (by simp [k])).symm.trans (pow_eq_zero_iff'.1 (show k b ^ n = 0 by rw [← map_pow, z, map_zero])).1
theorem v509967 [CharZero E] {w : κ → L} {mu : Λ → E} {P : MvPolynomial (κ ⊕ Λ) ℤ} (h : ∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (j : E →+* Ω),
    aeval (Sum.elim (φ ∘ w) (j ∘ mu)) P = 0) (j : E →+* Ω) {x : κ → Ω} (s : ∀ f : MvPolynomial κ ℤ, aeval w f = 0 → aeval x f = 0) :
    aeval (Sum.elim x (j ∘ mu)) P = 0 :=
  w179504 _ (RingHom.kerLift_injective (aeval (R := ℤ) w).toRingHom) (Ideal.Quotient.lift _ (aeval (R := ℤ) x).toRingHom s) j
    (fun l => Ideal.Quotient.mk _ (X l)) (fun l => (RingHom.kerLift_mk _ _).trans (aeval_X w l))
    (fun l => (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x l)) h
theorem v454453 [IsAlgClosed Ω] {p : Polynomial Ω} (h : ∀ a, p.eval a = 0 → a = 0) : ∃ k, ∀ j, p.coeff j = 0 ↔ j ≠ k := by
  have o : p ≠ 0 := fun e => one_ne_zero (h 1 (by simp [e]))
  obtain ⟨q, e, n⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p o 0
  have d : q.degree = 0 := by_contra fun d => let ⟨a, r⟩ := IsAlgClosed.exists_root q d
    n (Polynomial.dvd_iff_isRoot.2 (h a (by rw [e, Polynomial.eval_mul, r.eq_zero, mul_zero]) ▸ r))
  generalize p.rootMultiplicity 0 = k at e
  rw [Polynomial.eq_C_of_degree_eq_zero d, map_zero, sub_zero, mul_comm] at e
  refine ⟨k, fun j => ?_⟩
  have : q.coeff 0 ≠ 0 := fun z => o (by simp [e, z])
  simp [e, Polynomial.coeff_X_pow, this]
theorem w186667 {p : Polynomial Ω} {k : ℕ} {a : Ω} (h : ∀ j, p.coeff j = 0 ↔ j ≠ k) (e : p.eval a = 0) : a = 0 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_eq_single k (fun j _ n => by rw [(h j).2 n, zero_mul])
    fun n => by rw [Polynomial.notMem_support_iff.1 n, zero_mul]] at e
  exact (pow_eq_zero_iff'.1 ((mul_eq_zero.1 e).resolve_left fun z => (h k).1 z rfl)).1
theorem co {t : τ → Ω} {u : Λ → Ω} {μ : MvPolynomial (τ ⊕ Λ) ℤ} (h : ∀ m, aeval u ((sumAlgEquiv ℤ τ Λ μ).coeff m) = 0) :
    aeval (Sum.elim t u) μ = 0 := by
  have : ∀ μ, aeval (Sum.elim t u) μ = eval t (map (aeval u : _ →ₐ[ℤ] Ω) (sumAlgEquiv ℤ τ Λ μ)) := fun μ => by
    induction μ using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => simp only [map_add, a, b]
    | mul_X p i a => simp only [map_mul, a]; cases i <;> simp
  exact (this μ).trans ((congrArg (eval t) (MvPolynomial.ext _ 0 fun m => (coeff_map _ _ _).trans (h m))).trans (map_zero _))
theorem v777704 [CharZero Ω] {t : τ → Ω} {u : Λ → Ω} (i : AlgebraicIndependent ℤ t) (h : ∀ l, IsAlgebraic ℤ (u l)) :
    AlgebraicIndependent (Algebra.adjoin ℤ (range u)) t :=
  i.extendScalars _ (alg := (Subalgebra.isAlgebraic_iff _).1 (Algebra.isAlgebraic_adjoin_iff.2 (forall_mem_range.2 h)))
theorem v784864 [CharZero Ω] {n : ℕ} {x : Ω} (o : 0 < n) (h : IsAlgebraic ℤ (n * x)) : IsAlgebraic ℤ x :=
  inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 o.ne' : (n : Ω) ≠ 0) x ▸ (isAlgebraic_natCast n).inv.mul h
theorem w014151 [CharZero Ω] (q : ℚ) : IsAlgebraic ℤ (q : Ω) := by
  rw [Rat.cast_def, div_eq_mul_inv]; exact (isAlgebraic_intCast _).mul (isAlgebraic_natCast _).inv
theorem gen [CharZero L] [CharZero Ω] {y : τ → L} (i : AlgebraicIndependent ℤ y) {φ : MvPolynomial Λ L →+* Ω} (f : Function.Injective φ) :
    AlgebraicIndependent ℤ (Sum.elim (φ ∘ C ∘ y) (φ ∘ X)) := by
  have := (algebraicIndependent_equiv (Equiv.sumComm τ Λ)).2 (i.sumElim_comp (algebraicIndependent_X Λ L))
  convert this.map' (f := φ.toIntAlgHom) f
  ext (a | a) <;> rfl

variable [NumberField E] {B : ℝ}
variable (E) in
def w943200 (B : ℝ) : Set E := {x | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ B}
theorem w395834 {a : Λ → E} (b : 1 ≤ B) (i : ∀ l, a l ∈ w943200 E B) (t : ∀ x, x ∈ Algebra.adjoin ℚ (range a)) :
    Submodule.span ℚ (w943200 E (B ^ finrank ℚ E)) = ⊤ := by
  let V := fun k : ℕ => Submodule.span ℚ (w943200 E (B ^ k))
  have m : ∀ k, V k ≤ V (k + 1) := fun k => Submodule.span_mono fun x h => ⟨h.1, fun φ => (h.2 φ).trans (pow_le_pow_right₀ b k.le_succ)⟩
  have s : ∀ k, V (k + 1) ≤ V k → V k = ⊤ := fun k h => eq_top_iff.2 fun x _ => by
    suffices ∀ y ∈ V k, x * y ∈ V k from mul_one x ▸ this 1 (Submodule.subset_span ⟨isIntegral_one, fun φ => by simpa using one_le_pow₀ b⟩)
    induction t x using Algebra.adjoin_induction with
    | mem _ u =>
      obtain ⟨l, rfl⟩ := u
      exact fun y v => h ((Submodule.span_le (p := (V (k + 1)).comap (LinearMap.mulLeft ℚ (a l)))).2 (fun y v => Submodule.subset_span
        ⟨(i l).1.mul v.1, fun φ => by
          rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ']; exact mul_le_mul ((i l).2 φ) (v.2 φ) (norm_nonneg _) (zero_le_one.trans b)⟩) v)
    | algebraMap r => exact fun y v => Algebra.smul_def r y ▸ Submodule.smul_mem _ r v
    | add a b _ _ p q => exact fun y v => (add_mul a b y).symm ▸ add_mem (p trivial y v) (q trivial y v)
    | mul a b _ _ p q => exact fun y v => (mul_assoc a b y).symm ▸ p trivial _ (q trivial y v)
  have c : ∀ k, V k = ⊤ ∨ k ≤ finrank ℚ (V k) := fun k => by
    induction k with
    | zero => exact .inr (Nat.zero_le _)
    | succ k u =>
      exact u.elim (fun u => .inl (top_unique (u.ge.trans (m k)))) fun u => (em _).imp (fun v => top_unique ((s k v).ge.trans (m k)))
        fun v => u.trans_lt (Submodule.finrank_lt_finrank_of_lt ⟨m k, v⟩)
  exact (c _).elim id fun u => Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm u)
theorem w566004 (t : Submodule.span ℚ (w943200 E B) = ⊤) : |(discr E : ℝ)| ≤ ((finrank ℚ E).factorial * B ^ finrank ℚ E) ^ 2 := by
  classical
  obtain ⟨f, m, s, l⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (w943200 E B)
  let b₀ := Module.Basis.mk l (s.trans t).ge
  obtain ⟨b, m⟩ : ∃ b : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ℚ E, ∀ i, b i ∈ w943200 E B :=
    ⟨b₀.reindex (b₀.indexEquiv (integralBasis E)), fun i => by simpa [b₀] using m _⟩
  have c := Module.finrank_eq_card_basis b
  let P : Matrix _ _ ℤ := .of fun i j => (RingOfIntegers.basis E).repr ⟨b j, (m j).1⟩ i
  have e := Algebra.discr_of_matrix_vecMul (integralBasis E) ((integralBasis E).toMatrix b)
  rw [Module.Basis.toMatrix_map_vecMul, ← coe_discr, show (integralBasis E).toMatrix b = (Int.castRingHom ℚ).mapMatrix P from
    Matrix.ext fun i j => integralBasis_repr_apply E ⟨b j, (m j).1⟩ i, ← RingHom.map_det] at e
  have o : (1 : ℝ) ≤ |(P.det : ℝ)| := by
    exact_mod_cast Int.one_le_abs fun z => Algebra.discr_not_zero_of_basis ℚ b (by simp [e, z])
  let ε := Fintype.equivOfCardEq (c.symm.trans (AlgHom.card ℚ E ℂ).symm)
  have d := congrArg norm (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b ε)
  have k := Matrix.det_le (A := Algebra.embeddingsMatrixReindex ℚ ℂ b ε) (abv := NormedField.toAbsoluteValue ℂ) fun i j => (m i).2 (ε j).toRingHom
  rw [← c, nsmul_eq_mul] at k
  refine le_trans (le_trans ?_ d.le) ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) k 2))
  rw [e]
  simp only [eq_intCast, map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ o)
theorem w754461 (φ : E →+* ℂ) (x : E) : ‖φ x‖ ≤ Height.mulHeight₁ x := by
  classical
  rw [mulHeight₁_eq]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (finprod_induction _ le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ))]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans
    (le_mul_of_one_le_right (by positivity) (Finset.prod_induction _ _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun _ _ => one_le_pow₀ (le_max_right _ _)))
theorem w005041 {x : E} {r : ℝ} (h : Height.logHeight₁ x / finrank ℚ E ≤ r) : Height.mulHeight₁ x ≤ Real.exp (r * finrank ℚ E) := by
  rwa [div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos), Height.logHeight₁_eq_log_mulHeight₁, Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)] at h
theorem w750059 (y : Λ → E) {B : ℕ} (h : ∀ l, Height.mulHeight₁ (y l) ≤ B) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (mu : Λ → K) (j : K →+* E),
    j ∘ mu = y ∧ finrank ℚ K ≤ finrank ℚ E ∧
    |(discr K : ℝ)| ≤ (((finrank ℚ K).factorial * ((B.factorial * B.factorial) ^ finrank ℚ K) ^ finrank ℚ K) ^ 2 : ℕ) ∧
    ∀ l, IsIntegral ℤ (B.factorial * mu l) ∧ ∀ φ : K →+* ℂ, ‖φ (mu l)‖ ≤ B.factorial := by
  let K := IntermediateField.adjoin ℚ (range y)
  let mu : Λ → K := fun l => ⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have n : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have s : ∀ l, IsIntegral ℤ (B.factorial * mu l) ∧ ∀ φ : K →+* ℂ, ‖φ (mu l)‖ ≤ B.factorial := fun l => ⟨by
    obtain ⟨n, o, b, i⟩ := exists_nat_le_mulHeight₁ (y l)
    obtain ⟨c, e⟩ := Nat.dvd_factorial o.bot_lt (Nat.cast_le.1 (b.trans (h l)))
    rw [← isIntegral_algebraMap_iff (B := E), map_mul, map_natCast, e, Nat.cast_mul, mul_right_comm]
    exact i.mul (isIntegral_natCast c), fun φ => by
      rw [← ComplexEmbedding.lift_algebraMap_apply E]
      exact (w754461 _ _).trans ((h l).trans (Nat.cast_le.2 B.self_le_factorial))⟩
  refine ⟨K, inferInstance, inferInstance, mu, algebraMap K E, rfl, K.toSubmodule.finrank_le, ?_, s⟩
  push_cast
  refine w566004 (w395834 (a := fun l => B.factorial * mu l) (one_le_mul_of_one_le_of_one_le n n) (fun l => ⟨(s l).1, fun φ => ?_⟩) fun ⟨x, m⟩ => ?_)
  · rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((s l).2 φ) (zero_le_one.trans n)
  induction m using IntermediateField.adjoin_induction with
  | mem _ u =>
    obtain ⟨l, rfl⟩ := u
    convert Subalgebra.smul_mem _ (Algebra.subset_adjoin (mem_range_self l)) (B.factorial : ℚ)⁻¹
    simp [Algebra.smul_def, B.factorial_ne_zero, mu]
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add a b _ _ p q => exact add_mem p q
  | inv a _ p => exact Subalgebra.inv_mem_of_algebraic _ (x := ⟨_, p⟩) (Algebra.IsAlgebraic.isAlgebraic _)
  | mul a b _ _ p q => exact mul_mem p q
theorem w455305 {a : E} {B : ℕ} (i : IsIntegral ℤ a) (h : ∀ φ : E →+* ℂ, ‖φ a‖ ≤ B) : ∃ m : Polynomial ℤ, m ≠ 0 ∧ Polynomial.aeval a m = 0 ∧
    m.natDegree ≤ finrank ℚ E ∧ ∀ k, (m.coeff k).natAbs ≤ 2 ^ ((B + 1) * finrank ℚ E) := by
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  refine ⟨minpoly ℤ a, minpoly.ne_zero i, minpoly.aeval _ _, ?_, fun k => ?_⟩
  · rw [← (minpoly.monic i).natDegree_map (algebraMap ℤ ℚ), ← e]; exact minpoly.natDegree_le a
  have := Embeddings.coeff_bdd_of_norm_le h k
  rw [e, Polynomial.coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  norm_cast at this
  rw [pow_mul, pow_succ, mul_pow]
  exact this.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (max_le Nat.lt_two_pow_self.le Nat.one_le_two_pow) _) (Nat.choose_le_two_pow _ _))
end w858682.w338377
