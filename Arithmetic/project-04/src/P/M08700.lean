import P.M97993
import P.M19154
set_option autoImplicit false

namespace w258468.w553083.C
open IntermediateField Set w803620 w740347.w196953.J
variable {k K M σ : Type} [Field k] [Field K] [Field M] [Algebra k M] (δ : Derivation k M M) {f g y : M}
theorem v159054 {F : Type} [Field F] [CharZero F] [Algebra F M] (h : ∀ c, δ (algebraMap F M c) = 0) (n : δ f ≠ 0) : Transcendental F f := fun a => by
  have e : ∀ p : Polynomial F, δ (Polynomial.aeval f p) = Polynomial.aeval f p.derivative * δ f := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [map_add, a, b, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial, δ.leibniz, δ.leibniz_pow, h, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  exact mul_ne_zero ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F f)) n (by rw [← e, minpoly.aeval, map_zero])
theorem v858588 (a : f ≠ 0) (b : g ≠ 0) : δ (f * g) / (f * g) = δ f / f + δ g / g := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ a b, add_comm, mul_comm g]
theorem w652651 (a : f ≠ 0) (n : ℤ) : δ (f ^ n) / f ^ n = n * (δ f / f) := by
  rw [δ.leibniz_zpow, zpow_sub_one₀ a, smul_eq_mul, zsmul_eq_mul, div_eq_iff (zpow_ne_zero n a)]
  ring
theorem v023688 (s : Finset σ) {f : σ → M} (a : ∀ i, f i ≠ 0) : δ (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, δ (f i) / f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, v858588 δ (a i) (Finset.prod_ne_zero_iff.2 fun i _ => a i), ih]
theorem v447657 {I : ValuationSubring M} [IsDiscreteValuationRing I] (un : w369767 I y⁻¹) (f : M) : ∃ c : ℕ, I.valuation f ≤ I.valuation y ^ c := by
  by_cases m : f ∈ I
  · exact ⟨0, ((I.valuation_le_one_iff _).2 m).trans_eq (pow_zero _).symm⟩
  have w085608 : f ≠ 0 := fun e => m (e ▸ zero_mem I)
  obtain ⟨ϖ, p⟩ := IsDiscreteValuationRing.exists_irreducible I
  obtain ⟨n, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (⟨f⁻¹, (I.mem_or_inv_mem f).resolve_left m⟩ : I)) (fun e => inv_ne_zero w085608 (congrArg Subtype.val e)) p
  obtain ⟨u, e⟩ := a.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (p.maximalIdeal_eq ▸
    (I.valuation_lt_one_iff ⟨y⁻¹, (I.valuation_le_one_iff _).1 un.2.1.le⟩).2 un.2.1)) n)
  replace e : y⁻¹ ^ n = f⁻¹ * u := congrArg Subtype.val e
  rw [eq_inv_mul_iff_mul_eq₀ w085608, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero n (inv_eq_zero.not.1 un.1))] at e
  exact ⟨n, by rw [e, map_mul, map_pow]; exact mul_le_of_le_one_left' (I.valuation_le_one u)⟩
theorem w399479 {A B : Type} [Field A] [Field B] [Algebra A M] [Algebra B M] [Algebra B K] [Algebra K M] [IsScalarTower B K M] (ty : Transcendental K y)
    (n : ¬ Algebra.IsAlgebraic B K) (f : A →+* B) (h : ∀ x, algebraMap A M x = algebraMap B M (f x)) : 2 ≤ Algebra.trdeg A M := by
  let _ := f.toAlgebra
  have : IsScalarTower A B M := .of_algebraMap_eq h
  have := Algebra.transcendental_iff_not_isAlgebraic.2 n
  have : Algebra.Transcendental K M := ⟨y, ty⟩
  rw [← trdeg_add_eq A B, ← trdeg_add_eq B K, ← one_add_one_eq_two]
  exact le_add_left (add_le_add (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _)) (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _)))
variable [CharZero k] [Fintype σ] [DecidableEq σ]
theorem v233583 (w676138 : w846000) (w269440 : w866873) {z ξ : σ → M} {E : σ → Derivation k M M} (w357546 : w387038 z E) (n : w707046 E ξ ≠ 0) (x0 : ∀ i, ξ i ≠ 0) {a : σ → ℤ} (ha : ∀ i, δ (ξ i) / ξ i = a i)
    {j : σ} (w934057 : a j ≠ 0) (s : ℤ) : ∃ O π, w927134 k O ∧ w369767 O π ∧ (∀ f ≠ 0, ∀ r : ℤ, δ f / f = r → (r ≠ 0 → O.valuation f ≠ 1) ∧ (r = s → 1 ≤ O.valuation f)) ∧
      ∀ u, (∀ i, u i ∈ O) → O.valuation (w707046 E u) ≤ O.valuation π * O.valuation (w707046 E ξ / ∏ i, ξ i) := by
  have := w684624 k M
  obtain ⟨N, b, w314287, w277002, bs, hN⟩ : ∃ (N : Matrix σ σ ℤ) (b : ℤ), N.det ≠ 0 ∧ b ≠ 0 ∧ s * b ≤ 0 ∧ ∀ i, ∑ l, N l i * a l = if j = i then b else 0 := by
    obtain ⟨ε, e0, e⟩ : ∃ ε ≠ (0 : ℤ), s * (ε * a j) ≤ 0 := (le_total (s * a j) 0).elim (fun h => ⟨1, one_ne_zero, by linarith⟩) fun h => ⟨-1, by decide, by linarith⟩
    have d : (Matrix.updateRow 1 j a).det = a j := by rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]; rfl
    refine ⟨ε • (Matrix.updateRow 1 j a).adjugate, ε * a j, ?_, mul_ne_zero e0 w934057, e, fun i => ?_⟩
    · rw [Matrix.det_smul, Matrix.det_adjugate, d]
      exact mul_ne_zero (pow_ne_zero _ e0) (pow_ne_zero _ w934057)
    · have := congrFun₂ (Matrix.mul_adjugate (Matrix.updateRow 1 j a)) j i
      rw [Matrix.mul_apply, Matrix.updateRow_self, d] at this
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_comm (Matrix.adjugate _ _ _), this, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  obtain ⟨η, h0, hη⟩ : ∃ η : σ → M, (∀ i, η i ≠ 0) ∧ ∀ (d : Derivation k M M) i, d (η i) / η i = ∑ l, N l i * (d (ξ l) / ξ l) :=
    ⟨fun i => ∏ l, ξ l ^ N l i, fun i => Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (x0 l), fun d i =>
      (v023688 d _ fun l => zpow_ne_zero _ (x0 l)).trans (Finset.sum_congr rfl fun l _ => w652651 d (x0 l) _)⟩
  have he : ∀ i, δ (η i) / η i = (if j = i then b else 0 : ℤ) := fun i => by simp only [hη, ha, ← hN, Int.cast_sum, Int.cast_mul]
  have hj : δ (η j) / η j = b := by rw [he, ite_eq_left rfl]
  have hi : ∀ i ≠ j, δ (η i) = 0 := fun i q => (div_eq_zero_iff.1 (by rw [he, ite_eq_right q.symm, Int.cast_zero])).resolve_right (h0 i)
  have e : w707046 E η = (∏ i, η i) * (w707046 E ξ / (∏ i, ξ i) * N.det) := by
    rw [div_eq_inv_mul, ← Finset.prod_inv_distrib, w707046, w707046, ← Matrix.det_mul_row, Int.cast_det, ← Matrix.det_mul, ← Matrix.det_mul_row]
    exact congrArg _ (Matrix.ext fun s i => ((div_eq_iff (h0 i)).1 (hη (E s) i)).trans ((mul_comm _ _).trans (congrArg _ (Finset.sum_congr rfl fun l _ =>
      (mul_comm _ _).trans (congrArg (· * _) (div_eq_inv_mul _ _))))))
  have tb := w803620.w186228.w599178.w882322 w357546.tb (D := E) (h := η) (e ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => h0 i)
    (mul_ne_zero (div_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => x0 i)) (Int.cast_ne_zero.2 w314287)))
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k M, ∀ f, f ∈ F ↔ δ f = 0 :=
    ⟨{ carrier := {f | δ f = 0}
       mul_mem' := fun {f g} (p : _ = _) (q : _ = _) => (δ.leibniz f g).trans (by rw [p, q, smul_zero, smul_zero, add_zero])
       add_mem' := fun {f g} (p : _ = _) (q : _ = _) => (map_add δ f g).trans (by rw [p, q, add_zero])
       algebraMap_mem' := δ.map_algebraMap
       inv_mem' := fun f (p : _ = _) => (δ.leibniz_inv f).trans (by rw [p, smul_zero]) }, fun _ => .rfl⟩
  obtain ⟨O, -, t1, un⟩ := w609828 (f := (Polynomial.aeval (R := F) (η j)).toRingHom) (transcendental_iff_injective.1 (v159054 δ (fun c => (hF _).1 c.2) fun z =>
    w277002 (Int.cast_eq_zero.1 (hj.symm.trans (by rw [z, zero_div]))))) Polynomial.prime_X
  replace t1 : O.valuation (η j) < 1 := by simpa using t1
  replace un : ∀ f ≠ 0, δ f = 0 → O.valuation f = 1 := fun f p q => by
    simpa using un (.C ⟨f, (hF f).2 q⟩) fun d => p (congrArg Subtype.val (Polynomial.coeff_C_zero.symm.trans (Polynomial.X_dvd_iff.1 d)))
  obtain ⟨w726233, -, ⟨π, w145921⟩, -, lt, -⟩ := w269440 k M w357546.fg σ O η j ⟨tb, t1, fun P p q => un _ (mt (algebraicIndependent_iff.1 tb.1 P) p) ((hF _).1 (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d m => mul_mem (F.algebraMap_mem _) (prod_mem fun i w => pow_mem ((hF _).2 (hi i fun z => q ((MvPolynomial.mem_vars_iff_mem_support j).2 ⟨d, m, z ▸ w⟩))) _)))⟩
  obtain ⟨⟨Δ, w373924, -⟩, ch⟩ := w676138 k M w357546.fg σ η tb
  have w603763 : ∀ f ≠ 0, 0 < O.valuation f := fun f => (Valuation.pos_iff _).2
  refine ⟨O, π, w726233, w145921, fun f p r h => ?_, fun u m => ?_⟩
  · have w := mul_ne_zero (zpow_ne_zero b p) (zpow_ne_zero (-r) (h0 j))
    have := un _ w ((div_eq_zero_iff.1 (by rw [v858588 δ (left_ne_zero_of_mul w) (right_ne_zero_of_mul w), w652651 δ p, w652651 δ (h0 j), h, hj, Int.cast_neg]; ring)).resolve_right w)
    rw [map_mul, map_zpow₀, map_zpow₀, zpow_neg, mul_inv_eq_one₀ (zpow_pos (w603763 _ (h0 j)) r).ne'] at this
    refine ⟨fun q z => q ((zpow_eq_one_iff_right₀ zero_le t1.ne).1 (by rw [← this, z, one_zpow])), fun q => not_lt.1 fun z => ?_⟩
    refine (zpow_lt_one₀ (w603763 f p) z (mul_self_pos.2 w277002)).not_ge ?_
    rw [zpow_mul, this, ← zpow_mul, q]
    exact one_le_zpow_of_nonpos₀ (w603763 _ (h0 j)) t1.le bs
  · have := w145921.2.2 _ ((lt Δ w373924 u).2 m)
    rw [(ch z E w357546).2 Δ w373924 u, e, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_single j (fun i _ q => un _ (h0 i) (hi i q)) fun q => (q (Finset.mem_univ j)).elim,
      un _ (Int.cast_ne_zero.2 w314287) (δ.map_intCast _), mul_one, mul_right_comm, ← map_mul, mul_comm (η j)]
    exact mul_le_mul' this le_rfl
variable [Algebra k K] [Algebra K M] [IsScalarTower k K M] {R : ℕ → Submodule k K} {c : ℕ}
omit [CharZero k] in
theorem v804236 (ty : Transcendental K y) {n : ℕ} {g : K} (h : algebraMap K M g * y ^ n ∈ Submodule.span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}) : g ∈ R n := by
  obtain ⟨p, e, m⟩ : ∃ p : Polynomial K, Polynomial.aeval y p = algebraMap K M g * y ^ n ∧ p.coeff n ∈ R n := by
    refine Submodule.span_induction (p := fun f _ => ∃ p : Polynomial K, Polynomial.aeval y p = f ∧ p.coeff n ∈ R n) ?_ ⟨0, map_zero _, zero_mem _⟩ ?_ ?_ h
    · rintro _ ⟨a, -, g, m, rfl⟩
      refine ⟨.monomial a g, Polynomial.aeval_monomial _, ?_⟩
      rw [Polynomial.coeff_monomial]
      split_ifs with q
      exacts [q ▸ m, zero_mem _]
    · rintro _ _ - - ⟨p, rfl, a⟩ ⟨q, rfl, b⟩
      exact ⟨p + q, map_add _ _ _, Polynomial.coeff_add p q n ▸ add_mem a b⟩
    · rintro t _ - ⟨p, rfl, a⟩
      exact ⟨algebraMap k K t • p, by rw [map_smul, algebraMap_smul], by rw [Polynomial.coeff_smul, algebraMap_smul]; exact Submodule.smul_mem _ t a⟩
  rwa [transcendental_iff_injective.1 ty (e.trans (Polynomial.aeval_monomial _).symm), Polynomial.coeff_monomial, ite_eq_left rfl] at m
omit [CharZero k] in
theorem v224196 (ty : Transcendental K y) {S : Set K} (n : ¬ Algebra.IsAlgebraic (adjoin k S) K) {T : Set M} (h : T ⊆ algebraMap K M '' S) : 2 ≤ Algebra.trdeg (adjoin k T) M := by
  have le : adjoin k T ≤ (adjoin k S).map (IsScalarTower.toAlgHom k K M) := adjoin_le_iff.2 (h.trans (image_mono (subset_adjoin k S)))
  let e := (adjoin k S).equivMap (IsScalarTower.toAlgHom k K M)
  exact w399479 ty n (e.symm.toAlgHom.comp (IntermediateField.inclusion le)).toRingHom fun x => (congrArg Subtype.val (e.apply_symm_apply (IntermediateField.inclusion le x))).symm
variable {z : σ → K} {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (w357546 : w387038 z D) (w864189 : w387038 (Option.elim · y (algebraMap K M ∘ z)) E)
include w357546 w864189
theorem w568829 (s : Option σ) (g : K) : E s (algebraMap K M g) = algebraMap K M (s.elim 0 fun b => D b g) := by
  have := w357546.v709014
  refine (v113546 w357546.dual (IsScalarTower.toAlgHom k K M) (E s) g).trans ((Finset.sum_congr rfl fun b _ => congrArg (· * _) (w864189.dual s (some b))).trans ?_)
  cases s <;> simp
theorem v685860 : Transcendental K y :=
  have := w684624 k K
  v159054 (E none) (fun g => (w568829 w357546 w864189 none g).trans (map_zero _)) (((w864189.dual none none).trans (ite_eq_left rfl)).trans_ne one_ne_zero)
theorem w059037 {f : Option σ → M} {a : Option σ → ℕ} (h : ∀ i, ∃ g, f i = algebraMap K M g * y ^ a i) : ∃ G, y ^ 2 * w707046 E f = algebraMap K M G * y ^ (1 + ∑ i, a i) := by
  have : ∀ (s : Option σ) i, ∃ x : K, s.elim y (fun _ => 1) * E s (f i) = y ^ a i * algebraMap K M x := fun s i => by
    obtain ⟨g, e⟩ := h i
    rw [e, Derivation.leibniz, Derivation.leibniz_pow, w568829 w357546 w864189, show E s y = _ from w864189.dual s none]
    cases s with
    | none => exact ⟨a i * g, by cases a i <;> simp; ring⟩
    | some b => exact ⟨D b g, by simp⟩
  choose x hx using this
  have := (Matrix.det_mul_column _ (.of fun s i => E s (f i))).symm.trans ((congrArg _ (Matrix.ext hx)).trans
    (Matrix.det_mul_row (fun i => y ^ a i) ((algebraMap K M).mapMatrix (.of x))))
  rw [← RingHom.map_det, Finset.prod_pow_eq_pow_sum, Fintype.prod_option] at this
  simp only [Option.elim, Finset.prod_const_one, mul_one] at this
  exact ⟨_, by rw [sq, mul_assoc, w707046, this, pow_add, pow_one, mul_comm (algebraMap K M _), mul_assoc]⟩
theorem v537254 (w676138 : w846000) (w269440 : w866873) {𝒱 : Set (ValuationSubring M)} (hV : ∀ O ∈ 𝒱, ∀ g, w588642 E O 1 g 1 → O.valuation g ≤ O.valuation (y ^ 2)⁻¹)
    (hU : ∀ a g, g ∈ R a ↔ ∀ O ∈ 𝒱, algebraMap K M g * y ^ a ∈ O)
    (hc : ∀ w > 0, ∀ g ∈ R w, ∀ O, w927134 k O → (∃ a, algebraMap K M a ∉ O) → ∀ π, w369767 O π → w588642 E O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w * π ^ (w - w ⌈/⌉ w)) 1)
    (w162504 : ∀ (ξ : Option σ → M) Δ, w387038 (k := k) ξ Δ → ∀ J ≠ (0 : M), ∀ i₀, 2 ≤ Algebra.trdeg (adjoin k (range fun i => ξ i * Δ i J / J)) M →
      ∃ a ≠ (0 : Option σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : M) * (ξ i * Δ i J / J) = c)
    (al : Algebra.IsAlgebraic (adjoin k (Submodule.span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a} : Set M)) M) :
    ∃ m ≤ 2 * (1 + (Fintype.card σ + 1) * c), 0 < m ∧ R m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ R m, ∃ g' ∈ R m, a = g / g'}) K := by
  have w253539 : y ≠ 0 := w864189.tb.1.ne_zero none
  rw [isAlgebraic_adjoin_iff_top, Algebra.adjoin_span] at al
  obtain ⟨ξ, tb, hξ⟩ : ∃ ξ : Option σ → M, IsTranscendenceBasis k ξ ∧ ∀ i, ∃ a ≤ c, ∃ g ∈ R a, ξ i = algebraMap K M g * y ^ a := by
    obtain ⟨t, s, h⟩ := exists_isTranscendenceBasis_subset (R := k) {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}
    obtain ⟨e⟩ := Cardinal.eq.1 (w864189.tb.cardinalMk_eq h)
    exact ⟨_, h.comp_equiv e, fun i => s (e i).2⟩
  choose a ac g w011638 e using hξ
  obtain ⟨⟨Δ, w373924, -⟩, ch⟩ := w676138 k M w864189.fg _ ξ tb
  obtain ⟨n0, ch⟩ := ch _ E w864189
  have x0 := tb.1.ne_zero
  have w517334 : ∀ f : Option σ → M, ∀ O ∈ 𝒱, (∀ i, f i ∈ O) → y ^ 2 * w707046 E f ∈ O := fun f O m h => (O.valuation_le_one_iff _).1 (by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (hV O m _ ⟨f, h, by simp⟩)).trans_eq (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 w253539), map_one]))
  have w296434 : ∀ O ∈ 𝒱, ∀ i, ξ i ∈ O := fun O m i => e i ▸ (hU _ _).1 (w011638 i) O m
  have w702317 := fun O m => w517334 ξ O m (w296434 O m)
  have w847787 := mul_ne_zero (pow_ne_zero 2 w253539) n0
  obtain ⟨G, hG⟩ := w059037 w357546 w864189 fun i => ⟨g i, e i⟩
  generalize w513829 : y ^ 2 * w707046 E ξ = J at w702317 w847787 hG
  generalize hA : 1 + ∑ i, a i = A at hG
  have w031389 : algebraMap K M (G * G) * y ^ (2 * A) = J * J := by rw [hG, map_mul]; ring
  have w354531 : G * G ∈ R (2 * A) := (hU _ _).2 fun O m => w031389 ▸ mul_mem (w702317 O m) (w702317 O m)
  have w400965 := left_ne_zero_of_mul (w031389.trans_ne (mul_ne_zero w847787 w847787))
  have γ : ∀ i, ξ i * Δ i J / J ∈ algebraMap K M '' {a | ∃ g ∈ R (2 * A), ∃ g' ∈ R (2 * A), a = g / g'} := fun i => by
    have u : y ^ 2 * w707046 E (Function.update ξ i J) = J * Δ i J := by
      rw [ch Δ w373924, ← mul_assoc, w513829]
      refine congrArg _ ((congrArg _ (Matrix.ext fun s l => ?_)).trans ((Matrix.cramer_apply 1 (fun s => Δ s J) i).symm.trans (by rw [Matrix.cramer_one]; rfl)))
      rcases eq_or_ne l i with rfl | q
      · simp
      · simp [q, w373924.dual, Matrix.one_apply]
    obtain ⟨H, hH⟩ := w059037 w357546 w864189 (f := Function.update ξ i J) (a := Function.update a i A) fun l => by
      rcases eq_or_ne l i with rfl | q
      · exact ⟨G, by simp [← hG]⟩
      · exact ⟨g l, by simp [q, ← e]⟩
    have s : a i + (1 + ∑ l, Function.update a i A l) = 2 * A := by
      have := Finset.add_sum_erase _ a (Finset.mem_univ i)
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      omega
    have w : ξ i * (J * Δ i J) = algebraMap K M (g i * H) * y ^ (2 * A) := by rw [← u, hH, e i, map_mul, ← s, pow_add]; ring
    refine ⟨_, ⟨g i * H, (hU _ _).2 fun O m => w ▸ mul_mem (w296434 O m i) (u ▸ w517334 _ O m ((Function.forall_update_iff ξ fun _ x => x ∈ O).2 ⟨w702317 O m, fun l _ => w296434 O m l⟩)), _, w354531, rfl⟩, ?_⟩
    rw [map_div₀, div_eq_div_iff w400965 w847787]
    refine mul_right_cancel₀ (pow_ne_zero (2 * A) w253539) ?_
    linear_combination -(ξ i * Δ i J) * w031389 - J * w
  refine ⟨2 * A, Nat.mul_le_mul_left 2 (hA ▸ Nat.add_le_add_left (by simpa using Finset.sum_le_card_nsmul Finset.univ a c fun i _ => ac i) 1), by omega,
    (Submodule.ne_bot_iff _).2 ⟨_, w354531, (map_ne_zero _).1 w400965⟩, by_contra fun w173738 => ?_⟩
  obtain ⟨i, w465623⟩ : ∃ i, a i ≠ 0 := not_forall.1 fun q => n0 (Matrix.det_eq_zero_of_row_eq_zero none fun i => by
    rw [Matrix.of_apply, e i, q i, pow_zero, mul_one, w568829 w357546 w864189]
    exact map_zero _)
  obtain ⟨b, w277002, s, bi, hs⟩ := w162504 ξ Δ w373924 J w847787 i (v224196 (v685860 w357546 w864189) w173738 (range_subset_iff.2 γ))
  obtain ⟨j, w723868⟩ := Function.ne_iff.1 w277002
  obtain ⟨θ, hθ⟩ : ∃ θ : Derivation k M M, ∀ f, θ f = ∑ i, b i * ξ i * Δ i f :=
    ⟨∑ i, ((b i : M) * ξ i) • Δ i, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := M) (M := M)) _ _) f).trans (Finset.sum_apply _ _ _)⟩
  have t1 : ∀ i, θ (ξ i) / ξ i = b i := fun i => by simp [hθ, w373924.dual, x0 i]
  have t2 : θ J / J = s := by simp only [hθ, Finset.sum_div, ← hs, mul_assoc, mul_div_assoc]
  have p0 : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  have q0 := mul_ne_zero p0 (zpow_ne_zero (-1) w847787)
  obtain ⟨O, π, w726233, un, w573381, hl⟩ := v233583 θ w676138 w269440 w864189 n0 x0 t1 w723868 (b i + a i * (∑ i, b i - s))
  have one := (w573381 _ (mul_ne_zero (x0 i) (zpow_ne_zero (a i) q0)) _ (by
    rw [v858588 θ (x0 i) (zpow_ne_zero _ q0), w652651 θ q0, v858588 θ p0 (zpow_ne_zero _ w847787), v023688 θ _ x0, w652651 θ w847787, t2]
    simp only [t1]
    push_cast
    ring)).2 rfl
  have w575353 := mul_ne_zero (zpow_ne_zero (a i) (x0 j)) (zpow_ne_zero (-a j) (x0 i))
  have w408590 := (w573381 _ w575353 (a i * b j) (by
    rw [v858588 θ (left_ne_zero_of_mul w575353) (right_ne_zero_of_mul w575353), w652651 θ (x0 j), w652651 θ (x0 i), t1, t1, bi]
    simp)).1 (mul_ne_zero (Int.natCast_ne_zero.2 w465623) w723868)
  rw [show ξ j ^ (a i : ℤ) * ξ i ^ (-a j : ℤ) = algebraMap K M (g j ^ a i / g i ^ a j) by
    rw [zpow_neg, zpow_natCast, zpow_natCast, e i, e j, mul_pow, mul_pow, ← pow_mul, ← pow_mul', ← div_eq_mul_inv, mul_div_mul_right _ _ (pow_ne_zero _ w253539), map_div₀,
      map_pow, map_pow]] at w408590 w575353
  obtain ⟨u, w736026, h⟩ := hc _ (Nat.pos_of_ne_zero w465623) (g i) (w011638 i) O w726233 (not_forall.1 fun q => w408590 (((O.valuation_le_one_iff _).2 (q _)).antisymm (by
    rw [← inv_le_one₀ ((Valuation.pos_iff _).2 w575353), ← map_inv₀, ← map_inv₀]
    exact (O.valuation_le_one_iff _).2 (q _)))) π un
  replace h := h.trans ((one_mul _).trans_le (pow_le_pow_left' (hl u w736026) _))
  rw [← e, show a i ⌈/⌉ a i = 1 by simpa using smul_ceilDiv (Nat.pos_of_ne_zero w465623) (1 : ℕ), show (y ^ 2)⁻¹ = (∏ i, ξ i) * J ^ (-1 : ℤ) * (w707046 E ξ / ∏ i, ξ i) by
    rw [← w513829, zpow_neg_one]; field_simp, mul_pow, ← mul_assoc, map_mul, map_mul, ← zpow_natCast (_ * _), map_pow, map_pow, mul_pow, ← pow_sub_one_mul w465623 (O.valuation π),
    mul_comm, mul_assoc, mul_le_mul_iff_right₀ (pow_pos ((Valuation.pos_iff _).2 un.1) _), mul_le_mul_iff_left₀ (pow_pos ((Valuation.pos_iff _).2 (div_ne_zero n0 p0)) _)] at h
  exact (h.trans_lt un.2.1).not_ge one
end w258468.w553083.C
