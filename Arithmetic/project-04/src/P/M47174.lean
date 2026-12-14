import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace w456828.B.Z
open MvPolynomial Set
variable {L σ τ : Type} [Field L] [CharZero L] {s t : Set L} {x b : L}

abbrev w123946 (s : Set L) (x : L) : Prop := IsAlgebraic (Algebra.adjoin ℤ s) x
theorem w288192 (h : x ∈ s) : w123946 s x := isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin h⟩ : Algebra.adjoin ℤ s)
theorem w547770 {u : σ → L} (h : ∀ i, w123946 s (u i)) (P : MvPolynomial σ ℤ) : w123946 s (aeval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using isAlgebraic_int a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (h i)
theorem w436465 : w123946 s x ↔ x ∈ (AlgebraicIndependent.matroid ℤ L).closure s := by rw [AlgebraicIndependent.matroid_closure_eq]; rfl
theorem w251559 (h : ∀ x ∈ s, w123946 t x) (h' : w123946 s x) : w123946 t x :=
  w436465.2 (Matroid.closure_subset_closure_of_subset_closure (fun x m => w436465.1 (h x m)) (w436465.1 h'))
theorem w788286 {A : Type} [CommRing A] (x : A) (y : τ → A) (H : MvPolynomial (Option τ) ℤ) :
    (optionEquivLeft ℤ τ H).eval₂ (aeval y : _ →ₐ[ℤ] A) x = aeval (fun o : Option τ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]; cases i <;> simp
noncomputable def ev (y : τ → L) : MvPolynomial τ ℤ →+* Algebra.adjoin ℤ (range y) :=
  (aeval fun i => (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℤ (range y)) : _ →ₐ[ℤ] _)
theorem w362701 (y : τ → L) : (algebraMap _ L).comp (ev y) = (aeval y : _ →ₐ[ℤ] L) :=
  ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [ev]
theorem w084747 {y : τ → L} {H : MvPolynomial (Option τ) ℤ} (h : aeval (fun o : Option τ => o.elim x y) H = 0) {j}
    (c : aeval y ((optionEquivLeft ℤ τ H).coeff j) ≠ 0) : w123946 (range y) x :=
  ⟨(optionEquivLeft ℤ τ H).map (ev y), fun e => c ((RingHom.congr_fun (w362701 y) _).symm.trans (by
    rw [RingHom.comp_apply, ← Polynomial.coeff_map, e]; simp)), by rw [Polynomial.aeval_def, Polynomial.eval₂_map, w362701, w788286, h]⟩
theorem v010477 {y : τ → L} {u : σ → L} (i : AlgebraicIndependent (Algebra.adjoin ℤ (range u)) y) {μ : MvPolynomial (τ ⊕ σ) ℤ}
    (h : aeval (Sum.elim y u) μ = 0) (a) : aeval u ((sumAlgEquiv ℤ τ σ μ).coeff a) = 0 := by
  have : ∀ μ, aeval y (map (ev u) (sumAlgEquiv ℤ τ σ μ)) = aeval (Sum.elim y u) μ := fun μ => by
    induction μ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp]; cases i <;> simp [ev]
  refine (RingHom.congr_fun (w362701 u) _).symm.trans ?_
  rw [RingHom.comp_apply, ← coeff_map, show map (ev u) _ = 0 from algebraicIndependent_iff.1 i _ ((this μ).trans h)]
  simp
theorem v072991 (K : Type) [CommRing K] [Algebra K L] [FaithfulSMul K L] (u : σ → L) :
    ∃ S : Set σ, (AlgebraicIndependent K fun i : S => u i) ∧ ∀ i, IsAlgebraic (Algebra.adjoin K (u '' S)) (u i) := by
  obtain ⟨I, h⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis (range u) (subset_univ _)
  obtain ⟨i, m, h⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 h
  obtain ⟨S, rfl, j⟩ := exists_image_eq_injOn_of_subset_range m
  exact ⟨S, (algebraicIndependent_image j).2 i, fun l => h _ ⟨l, rfl⟩⟩
theorem w029846 (P : MvPolynomial σ ℚ) : ∃ (d : ℤ) (Q : MvPolynomial σ ℤ), d ≠ 0 ∧ map (algebraMap ℤ ℚ) Q = d * P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, C a.num, by simp, by rw [map_C, ← map_intCast (C : ℚ →+* _), ← C_mul]; simp⟩
  | add p q hp hq =>
    obtain ⟨d, Q, h, e⟩ := hp
    obtain ⟨d', Q', h', e'⟩ := hq
    exact ⟨d * d', d' * Q + d * Q', mul_ne_zero h h', by simp only [map_add, map_mul, map_intCast, e, e']; push_cast; ring⟩
  | mul_X p i hp => obtain ⟨d, Q, h, e⟩ := hp; exact ⟨d, Q * X i, h, by rw [map_mul, e, map_X, mul_assoc]⟩
theorem w390991 {u : σ → L} : AlgebraicIndependent ℚ u ↔ AlgebraicIndependent ℤ u := by
  refine ⟨fun h => h.restrictScalars (algebraMap ℤ ℚ).injective_int, fun h => algebraicIndependent_iff.2 fun P e => ?_⟩
  obtain ⟨d, Q, o, k⟩ := w029846 P
  rw [algebraicIndependent_iff.1 h Q (by rw [← aeval_map_algebraMap ℚ, k, map_mul, e, mul_zero]), map_zero] at k
  exact (mul_eq_zero.1 k.symm).resolve_left (Int.cast_ne_zero.2 o)
theorem w468006 {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (c : σ → A) (P : MvPolynomial σ ℤ) :
    φ (aeval c P) = aeval (φ ∘ c) P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
variable [Finite σ] [Finite τ] {y : τ → L} {u : σ → L}
theorem w361913 (i : AlgebraicIndependent ℤ y) (h : ∀ l, w123946 (range u) (y l)) : Nat.card τ ≤ Nat.card σ := by
  have := (AlgebraicIndependent.matroid_indep_iff.2 i.coe_range).encard_le_eRk_of_subset
    (X := (AlgebraicIndependent.matroid ℤ L).closure (range u)) (by rintro _ ⟨l, rfl⟩; exact w436465.1 (h l))
  rw [Matroid.eRk_closure_eq, ← image_univ, ← image_univ, i.injective.injOn.encard_image] at this
  simpa [ENat.card_eq_coe_natCard] using this.trans ((Matroid.eRk_le_encard _ _).trans (encard_image_le _ _))
theorem w604298 (i : AlgebraicIndependent ℤ y) (h : ¬ AlgebraicIndependent ℤ u) : ∃ T : Set τ,
    (AlgebraicIndependent (Algebra.adjoin ℤ (range u)) fun t : T => y t) ∧ Nat.card τ < Nat.card (T ⊕ σ) := by
  obtain ⟨S, p, q⟩ := v072991 ℤ u
  obtain ⟨T, p', q'⟩ := v072991 (Algebra.adjoin ℤ (range u)) y
  have := w361913 (u := Sum.elim (fun t : T => y t) fun i : S => u i) i fun l => w251559 (s := range u ∪ y '' T) (by
    rintro _ (⟨k, rfl⟩ | ⟨k, m, rfl⟩)
    exacts [w251559 (by rintro _ ⟨k, m, rfl⟩; exact w288192 ⟨.inr ⟨k, m⟩, rfl⟩) (q k), w288192 ⟨.inl ⟨k, m⟩, rfl⟩])
    (by rw [w123946, Algebra.adjoin_union_eq_adjoin_adjoin]; exact q' l)
  obtain ⟨k, m⟩ := not_forall.1 fun c : ∀ k, k ∈ S => h (p.comp (fun k => ⟨k, c k⟩) fun _ _ e => congrArg Subtype.val e)
  have := Finite.card_subtype_lt (p := (· ∈ S)) m
  exact ⟨T, p', by rw [Nat.card_sum] at *; exact lt_of_le_of_lt ‹_ ≤ _› (Nat.add_lt_add_left this _)⟩
theorem w768470 [Nonempty σ] (i : AlgebraicIndependent ℤ y) (h : ∀ l, w123946 (range u) (y l)) (c : Nat.card σ ≤ Nat.card τ + 1) :
    ∃ j : σ, AlgebraicIndependent ℤ fun k : {k // k ≠ j} => u k := by
  obtain ⟨S, p, q⟩ := v072991 ℤ u
  have := w361913 (u := fun i : S => u i) i fun l => w251559 (by rintro _ ⟨k, rfl⟩; rw [← image_eq_range]; exact q k) (h l)
  have e := ncard_add_ncard_compl S
  obtain ⟨j, m⟩ := (ncard_le_one_iff_subset_singleton (s := Sᶜ)).1 (by rw [Nat.card_coe_set_eq] at this; omega)
  exact ⟨j, p.comp (fun k : {k // k ≠ j} => ⟨k, not_not.1 fun c => k.2 (m c)⟩) fun _ _ e => Subtype.ext (congrArg (·.1) e :)⟩
def w518530 (u : σ → L) : Prop := ∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (u l)
theorem w518530.ex (h : w518530 u) : ∃ R : MvPolynomial σ ℤ, aeval u R = 0 ∧ constantCoeff R ≠ 0 := by
  let f : MvPolynomial σ ℚ →+* L := (aeval u : _ →ₐ[ℚ] L)
  by_cases c : (RingHom.ker constantCoeff).map f.rangeRestrict = ⊤
  · obtain ⟨P, m, e⟩ := (Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective).1 (c.ge (Submodule.mem_top (x := 1)))
    obtain ⟨d, Q, o, k⟩ := w029846 (1 - P)
    refine ⟨Q, by rw [← aeval_map_algebraMap ℚ, k, map_mul, map_sub, show aeval u P = 1 from congrArg Subtype.val e]; simp, fun z => o ?_⟩
    simpa [constantCoeff_map, z, RingHom.mem_ker.1 m] using (congrArg constantCoeff k).symm
  · obtain ⟨O, p, q⟩ := Ideal.image_subset_nonunits_valuationSubring _ c
    obtain ⟨l, m⟩ := h O fun r => p ⟨C r, by simp [f]⟩
    exact (m.not_gt (O.mem_nonunits_iff.1 (q ⟨_, Ideal.mem_map_of_mem _ (show X l ∈ _ by simp), by simp [f]⟩))).elim
theorem w518530.proj (h : w518530 u) (j : σ) {μ : MvPolynomial {k // k ≠ j} ℤ} (e : aeval (fun k : {k // k ≠ j} => u k / u j) μ = 0) {v}
    (c : eval v μ ≠ 0) : w518530 fun k : {k // k ≠ j} => u k - v k * u j := fun O q => by
  classical
  by_contra! z
  have w136914 : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  by_cases o : O.valuation (u j) < 1
  · obtain ⟨l, m⟩ := h O q
    refine m.not_gt (if e : l = j then e ▸ o else ?_)
    rw [← sub_add_cancel (u l) (v ⟨l, e⟩ * u j)]
    exact O.valuation.map_add_lt (z ⟨l, e⟩) (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (w136914 _)) zero_le' o)
  · have n : u j ≠ 0 := fun e => o (by simp [e])
    have k : ∀ k : {k // k ≠ j}, O.valuation (u k / u j - v k) < 1 := fun k => by
      rw [div_sub' n, mul_comm, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 n)]; exact (z k).trans_le (not_lt.1 o)
    have k' : ∀ P : MvPolynomial {k // k ≠ j} ℤ, O.valuation (aeval (fun k : {k // k ≠ j} => u k / u j) P - eval v P) < 1 := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => convert O.valuation.map_add_lt hp hq using 2; simp only [map_add]; push_cast; ring
      | mul_X p i hp =>
        have m := fun {a} (h : O.valuation a < 1) n => (map_mul _ _ _).trans_lt
          (mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (w136914 n)) zero_le' h)
        convert O.valuation.map_add_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right hp.le zero_le' (k i)))
          (O.valuation.map_add_lt (m hp (v i)) (m (k i) (eval v p))) using 2
        simp only [map_mul, aeval_X, eval_X]; push_cast; ring
    have := mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (q (eval v μ : ℚ)⁻¹)) zero_le' (k' μ)
    rw [e, zero_sub, Valuation.map_neg, ← map_mul, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel₀ (Int.cast_ne_zero.2 c), map_one] at this
    exact this.false
theorem v749107 {μ : MvPolynomial σ ℤ} (h : μ ≠ 0) : ∃ v : σ → ℤ, (∀ i, (v i).natAbs ≤ μ.totalDegree) ∧ eval v μ ≠ 0 := by
  by_contra! c
  exact h (eq_zero_of_eval_zero_at_prod_finset μ (fun _ => Finset.Icc 0 μ.totalDegree)
    (fun i => by simpa using Nat.lt_succ_of_le (degreeOf_le_totalDegree μ i)) fun v m => c v fun i => by
      have := Finset.mem_Icc.1 (m i); omega)
theorem w844389 {P : MvPolynomial σ ℤ} (h : P ≠ 0) (e : aeval u P = 0) : ∃ W, Prime W ∧ W ∣ P ∧ aeval u W = 0 := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ P i => exact ((i.map (aeval u)).ne_zero e).elim
  | h₃ P W o p ih =>
    rcases mul_eq_zero.1 ((map_mul _ _ _).symm.trans e) with e | e
    exacts [⟨W, p, dvd_mul_right _ _, e⟩, let ⟨V, a, b, c⟩ := ih o e; ⟨V, a, b.mul_left _, c⟩]
theorem w269440 (i : AlgebraicIndependent ℤ y) {W R : MvPolynomial (Option τ) ℤ} (p : Prime W)
    (h : aeval (fun o : Option τ => o.elim x y) W = 0) (h' : aeval (fun o : Option τ => o.elim x y) R = 0) : W ∣ R := by
  rw [← w788286] at h h'
  replace p := (MulEquiv.prime_iff (optionEquivLeft ℤ τ)).2 p
  rw [← map_dvd_iff (optionEquivLeft ℤ τ), ← AdjoinRoot.mk_eq_zero]
  generalize optionEquivLeft ℤ τ W = q, optionEquivLeft ℤ τ R = r at *
  have := AdjoinRoot.isDomain_of_prime p
  by_contra c
  obtain ⟨t, o, d⟩ := IsAlgebraic.exists_nonzero_dvd (R := MvPolynomial τ ℤ) (AdjoinRoot.aeval_eq r ▸
    Algebra.adjoin_le (S := Subalgebra.algebraicClosure _ _) (by rintro _ rfl; exact ⟨q, p.ne_zero, by simp⟩)
      (Polynomial.aeval_mem_adjoin_singleton _ (AdjoinRoot.root q))) (mem_nonZeroDivisors_of_ne_zero c)
  have := map_dvd (AdjoinRoot.lift _ x h) d
  rw [AdjoinRoot.lift_mk, h', zero_dvd_iff, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of] at this
  exact o (algebraicIndependent_iff.1 i t this)
theorem low {A : Type} [CommRing A] [IsDomain A] {β : A} {t : τ → A} {μ : MvPolynomial (Option τ) ℤ} (o : μ ≠ 0) (n : β ≠ 0)
    (h : aeval (fun o : Option τ => o.elim β t) μ = 0) :
    ∃ j, (optionEquivLeft ℤ τ μ).coeff j ≠ 0 ∧ β ∣ aeval t ((optionEquivLeft ℤ τ μ).coeff j) := by
  rw [← w788286] at h
  replace o := (map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 o
  generalize optionEquivLeft ℤ τ μ = q at *
  refine ⟨_, Polynomial.coeff_natTrailingDegree_ne_zero.2 o, ?_⟩
  obtain ⟨r, e⟩ := Polynomial.X_pow_dvd_iff.2 fun d => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := q)
  generalize q.natTrailingDegree = j at e
  subst e
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, ← r.X_mul_divX_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [show Polynomial.coeff (Polynomial.X ^ j * r) j = r.coeff 0 from (congrArg _ (zero_add j).symm).trans (Polynomial.coeff_X_pow_mul r j 0)]
  exact ⟨_, (eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ n))).trans (mul_neg _ _).symm⟩
theorem w320933 {A B : Type} (f : A → B) (a : A) (t : τ → A) :
    (f ∘ fun o : Option τ => o.elim a t) = fun o => o.elim (f a) (f ∘ t) := funext (by rintro (_ | _) <;> rfl)
theorem w926000 {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {β : A} {t : τ → A} {μ : MvPolynomial (Option τ) ℤ} (o : μ ≠ 0) (n : (β : L) ≠ 0)
    (h : aeval (fun o : Option τ => o.elim (β : L) (A.subtype ∘ t)) μ = 0) (z : φ β = 0) :
    ∃ j, (optionEquivLeft ℤ τ μ).coeff j ≠ 0 ∧ aeval (φ ∘ t) ((optionEquivLeft ℤ τ μ).coeff j) = 0 := by
  obtain ⟨j, p, q⟩ := low (β := β) (t := t) o (fun e => n (by rw [e]; rfl)) (Subtype.ext ((w468006 A.subtype _ μ).trans (by rw [w320933]; exact h)))
  have := map_dvd φ q
  rw [z, zero_dvd_iff, w468006] at this
  exact ⟨j, p, this⟩
theorem w884758 (A : Type) [CommRing A] [IsDomain A] [CharZero A] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (φ : A →+* Ω), Function.Injective φ :=
  ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance, inferInstance, (algebraMap (FractionRing A) _).comp (algebraMap A _),
    (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)⟩
theorem gen (γ : Type) : ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (c : γ → Ω), AlgebraicIndependent ℤ c := by
  obtain ⟨Ω, a, b, c, φ, i⟩ := w884758 (MvPolynomial γ ℤ)
  refine ⟨Ω, a, b, c, φ ∘ X, algebraicIndependent_iff.2 fun p e => ?_⟩
  rw [← w468006, aeval_X_left_apply] at e
  exact i (e.trans (map_zero φ).symm)
theorem w576049 {L' : Type} [Field L'] [CharZero L'] (φ : L →+* L') (h : AlgebraicIndependent ℚ y) : AlgebraicIndependent ℚ (φ ∘ y) :=
  w390991.2 (algebraicIndependent_iff.2 fun P o => algebraicIndependent_iff.1 (w390991.1 h) P (by rwa [← w468006, map_eq_zero] at o))
section
variable {κ : Type} (H : κ → MvPolynomial (Option τ) ℤ) (a b : σ → MvPolynomial (τ ⊕ κ) ℤ)
noncomputable def v956908 : (κ ⊕ κ) ⊕ (σ ⊕ σ) → MvPolynomial (σ ⊕ (τ ⊕ κ) ⊕ (κ ⊕ σ)) ℤ
  | .inl (.inl l) => rename (fun o : Option τ => .inr (.inl (o.elim (.inr l) .inl))) (H l)
  | .inl (.inr l) => rename (.inr ∘ .inl ∘ .inl) (optionEquivLeft ℤ τ (H l)).leadingCoeff * X (.inr (.inr (.inl l))) - 1
  | .inr (.inl i) => rename (.inr ∘ .inl) (b i) * X (.inl i) - rename (.inr ∘ .inl) (a i)
  | .inr (.inr i) => rename (.inr ∘ .inl) (b i) * X (.inr (.inr (.inr i))) - 1
variable {H a b}
theorem w917026 : (∃ z, ∀ i, aeval (Sum.elim u z) (v956908 H a b i) = 0) ↔ ∃ (y : τ → L) (w : κ → L),
    (∀ l, aeval (fun o : Option τ => o.elim (w l) y) (H l) = 0 ∧ aeval y (optionEquivLeft ℤ τ (H l)).leadingCoeff ≠ 0) ∧
      ∀ i, aeval (Sum.elim y w) (b i) ≠ 0 ∧ aeval (Sum.elim y w) (b i) * u i = aeval (Sum.elim y w) (a i) := by
  have E : ∀ (z : (τ ⊕ κ) ⊕ (κ ⊕ σ) → L) l, (Sum.elim u z ∘ fun o : Option τ => .inr (.inl (o.elim (.inr l) .inl))) =
    fun o => o.elim (z (.inl (.inr l))) ((z ∘ .inl) ∘ .inl) := fun z l => funext (by rintro (_ | _) <;> rfl)
  simp only [Sum.forall, v956908, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero, E]
  refine ⟨fun ⟨z, s⟩ => ⟨(z ∘ .inl) ∘ .inl, (z ∘ .inl) ∘ .inr, fun l => ⟨s.1.1 l, left_ne_zero_of_mul_eq_one (s.1.2 l)⟩, fun i => ?_⟩,
    fun ⟨y, w, p, q⟩ => ⟨Sum.elim (Sum.elim y w) (Sum.elim (fun l => (aeval y (optionEquivLeft ℤ τ (H l)).leadingCoeff)⁻¹)
      fun i => (aeval (Sum.elim y w) (b i))⁻¹), ⟨fun l => (p l).1, fun l => mul_inv_cancel₀ (p l).2⟩, fun i => (q i).2,
        fun i => mul_inv_cancel₀ (q i).1⟩⟩
  rw [Sum.elim_comp_inl_inr]
  exact ⟨left_ne_zero_of_mul_eq_one (s.2.2 i), s.2.1 i⟩
theorem w376738 (h : ∃ z, ∀ i, aeval (Sum.elim u z) (v956908 H a b i) = 0) (i : AlgebraicIndependent ℚ u) : Nat.card σ ≤ Nat.card τ := by
  obtain ⟨y, w, p, q⟩ := w917026.1 h
  have A : ∀ v, w123946 (range y) (Sum.elim y w v) := by
    rintro (t | l)
    exacts [w288192 ⟨t, rfl⟩, w084747 (p l).1 (p l).2]
  exact w361913 (w390991.1 i) fun l => .of_mul (mem_nonZeroDivisors_of_ne_zero (q l).1) (w547770 A _) ((q l).2 ▸ w547770 A _)
end
theorem lead (i : AlgebraicIndependent ℚ y) {H : MvPolynomial (Option τ) ℤ} (h : H ≠ 0) : aeval y (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 :=
  mt (algebraicIndependent_iff.1 (w390991.1 i) _) (Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h))
theorem w518530.v761359 {u : Option σ → L} (f : w518530 u) (i : AlgebraicIndependent ℤ (u ∘ some)) : ¬ AlgebraicIndependent ℤ u ∧
    ∀ P : MvPolynomial (Option σ) ℤ, P ≠ 0 → aeval u P = 0 → ∃ W, W ∣ P ∧ aeval u W = 0 ∧ ∀ {κ : Type} (p : Option σ → MvPolynomial κ ℤ),
      (∀ i, constantCoeff (p i) = 0) → constantCoeff (aeval p W) ≠ 0 := by
  obtain ⟨R, r, n⟩ := f.ex
  refine ⟨fun i => n (by rw [algebraicIndependent_iff.1 i R r, map_zero]), fun P o e => ?_⟩
  obtain ⟨W, q, d, z⟩ := w844389 o e
  have E : (fun o : Option σ => o.elim (u none) (u ∘ some)) = u := funext (by rintro (_ | _) <;> rfl)
  refine ⟨W, d, z, fun p b a => n (eq_zero_of_zero_dvd ?_)⟩
  rw [w468006, show constantCoeff ∘ p = 0 from funext b, aeval_zero] at a
  rw [← show constantCoeff W = 0 from a]
  exact map_dvd _ (w269440 (x := u none) i q (by rwa [E]) (by rwa [E]))
theorem w216519 (j : σ) (i : AlgebraicIndependent ℤ fun k : {k // k ≠ j} => u k / u j) :
    ∃ j : σ, AlgebraicIndependent ℤ fun k : {k // k ≠ j} => u k := by
  classical
  have := Nonempty.intro j
  exact w768470 i (fun l => by rw [div_eq_mul_inv]; exact (w288192 (mem_range_self _)).mul (w288192 (mem_range_self _)).inv)
    ((Nat.card_congr (Equiv.optionSubtypeNe j)).symm.trans Finite.card_option).le
theorem w431895 {F ι : Type} [CommRing F] (f : σ → ι) (x : ι → F) (p : MvPolynomial σ ℤ) :
    aeval x (aeval (fun o => (X (f o) : MvPolynomial ι F)) p) = aeval (x ∘ f) p :=
  (w468006 (aeval x : _ →ₐ[F] F).toRingHom _ p).trans (congrArg (aeval · p) (funext fun _ => aeval_X _ _))
theorem v113546 {F ι : Type} [CommRing F] [Fintype ι] [Fintype σ] (f : σ → ι) (x v : ι → F) (P : MvPolynomial σ ℤ) :
    ∑ l, v l * aeval x (pderiv l (aeval (fun o => (X (f o) : MvPolynomial ι F)) P)) = ∑ o, v (f o) * aeval (x ∘ f) (pderiv o P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hp, w431895, pderiv_X,
      Pi.single_apply, apply_ite (aeval _), map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
theorem v508129 {F ι π : Type} [Field F] [Fintype ι] [Fintype π] (S : Finset ι) (x v : ι ⊕ π → F) (i : ι) (P : MvPolynomial (Option S) ℤ)
    (d : aeval (fun o : Option S => o.elim (x (.inl i)) fun t : S => x (.inl t)) (pderiv none P) ≠ 0)
    (p : ∀ l ∈ S.disjSum Finset.univ, v l = 0) (h : ∑ l, v l * aeval x (pderiv l
      (aeval (fun o : Option S => (X (.inl (o.elim i Subtype.val)) : MvPolynomial (ι ⊕ π) F)) P)) = 0) : v (.inl i) = 0 := by
  rw [v113546, Fintype.sum_option, Finset.sum_eq_zero fun t _ => by rw [p _ (by simp), zero_mul], add_zero] at h
  exact (mul_eq_zero.1 h).resolve_right (by convert d using 3; exact congrArg aeval (w320933 (τ := S) (x ∘ .inl) i Subtype.val))
theorem w190780 {P W : MvPolynomial σ ℤ} {e : ℕ} (o : P ≠ 0) (d : W ∣ P) (h : P.totalDegree ≤ e) :
    ∑ a ∈ W.support, (W.coeff a).natAbs ≤ 2 ^ (3 * (e + 1) ^ Nat.card σ) * ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  let ε := Finite.equivFin σ
  let φ : MvPolynomial σ ℤ →ₐ[ℤ] Polynomial ℤ := aeval fun i => .X ^ (e + 1) ^ (ε i : ℕ)
  let wt : (σ →₀ ℕ) → ℕ := fun a => ∑ i, a (ε.symm i) * (e + 1) ^ (i : ℕ)
  have hφ : ∀ Q k, (φ Q).coeff k = ∑ a ∈ Q.support, if wt a = k then Q.coeff a else 0 := fun Q k => by
    have := Fintype.ofFinite σ
    conv_lhs => rw [Q.as_sum, map_sum, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← ε.symm.prod_comp]
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, Equiv.apply_symm_apply, mul_comm ((e + 1) ^ _), Polynomial.algebraMap_eq,
      Polynomial.coeff_C_mul_X_pow, eq_comm, wt]
  generalize hN : (e + 1) ^ Nat.card σ = N
  have k : ∀ Q : MvPolynomial σ ℤ, Q.totalDegree ≤ e → (φ Q).support ⊆ Finset.range N ∧ Q.support.card ≤ N ∧
      ∀ a ∈ Q.support, (φ Q).coeff (wt a) = Q.coeff a := fun Q h => by
    have w : ∀ a (m : a ∈ Q.support), wt a = finFunctionFinEquiv fun i => (⟨a (ε.symm i), Nat.lt_succ_of_le
      ((monomial_le_degreeOf _ m).trans ((degreeOf_le_totalDegree _ _).trans h))⟩ : Fin (e + 1)) := fun a m => by rw [finFunctionFinEquiv_apply]
    have l : ∀ a ∈ Q.support, wt a ∈ Finset.range N := fun a m => Finset.mem_range.2 (by rw [w a m, ← hN]; exact Fin.is_lt _)
    have i : InjOn wt Q.support := fun a m a' m' q => Finsupp.ext fun i => by
      simpa using congrFun (finFunctionFinEquiv.injective (Fin.ext ((w a m).symm.trans (q.trans (w a' m'))))) (ε i)
    refine ⟨fun k m => ?_, by simpa using Finset.card_le_card_of_injOn wt l i, fun a m => ?_⟩
    · obtain ⟨a, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hφ Q k ▸ Polynomial.mem_support_iff.1 m)
      exact (show wt a = k from not_not.1 fun c => z (if_neg c)) ▸ l a m
    · rw [hφ, Finset.sum_eq_single_of_mem a m fun b m' n => if_neg fun q => n (i m' m q), if_pos rfl]
  obtain ⟨w247127, w187560, w850106⟩ := k W ((totalDegree_le_of_dvd_of_isDomain d o).trans h)
  obtain ⟨p1, -, w042049⟩ := k P h
  obtain ⟨Q, rfl⟩ := d
  have hB : ∀ k, ((φ (W * Q)).coeff k).natAbs ≤ ∑ a ∈ (W * Q).support, ((W * Q).coeff a).natAbs := fun k => by
    rw [hφ]
    exact (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by split_ifs <;> simp)
  have q0 : φ Q ≠ 0 := fun z => by
    obtain ⟨a, m⟩ := support_nonempty.2 o
    exact mem_support_iff.1 m (by rw [← w042049 a m, map_mul, z]; simp)
  generalize ∑ a ∈ (W * Q).support, ((W * Q).coeff a).natAbs = B at hB
  have hM : ((φ W).map (Int.castRingHom ℂ)).mahlerMeasure ≤ N * B := by
    refine (le_mul_of_one_le_right (Polynomial.mahlerMeasure_nonneg _) (Polynomial.one_le_mahlerMeasure_of_ne_zero q0)).trans ?_
    rw [← Polynomial.mahlerMeasure_mul, ← Polynomial.map_mul, ← map_mul]
    refine (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans ((Finset.sum_le_card_nsmul _ _ (B : ℝ) fun k _ => ?_).trans ?_)
    · change ‖_‖ ≤ _
      rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hB k
    · rw [nsmul_eq_mul]; gcongr
      simpa using Finset.card_le_card ((Polynomial.support_map_subset _ _).trans p1)
  have dg : ((φ W).map (Int.castRingHom ℂ)).natDegree ≤ N := Polynomial.natDegree_map_le.trans
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k m => not_not.1 fun c => by
      have := Finset.mem_range.1 (w247127 (Polynomial.mem_support_iff.2 c)); omega)
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ N * (N * B)) fun a m => ?_).trans ?_
  · have := (Polynomial.norm_coeff_le_choose_mul_mahlerMeasure (wt a) _).trans (mul_le_mul (Nat.cast_le.2
      ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos dg))) hM (Polynomial.mahlerMeasure_nonneg _) (by positivity))
    rw [Polynomial.coeff_map, w850106 a m, eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at this
    exact_mod_cast this
  · have := (Nat.lt_two_pow_self (n := N)).le
    calc _ ≤ 2 ^ N * (2 ^ N * (2 ^ N * B)) := by rw [smul_eq_mul]; gcongr; exact w187560.trans this
      _ = _ := by ring

end w456828.B.Z
