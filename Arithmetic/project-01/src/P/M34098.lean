import Mathlib
set_option autoImplicit false

namespace w740347.v879065
open MvPolynomial Matrix
noncomputable section
variable {k Q L ι : Type} [Field k] [Field Q] [Field L] [Algebra k Q] [Algebra Q L] {E : IntermediateField k Q}
  {I : Ideal (MvPolynomial ι Q)} {P : MvPolynomial ι Q} {Y : Set (ι → Q)} {F F' : ι → MvPolynomial ι Q} {δ : ℕ}

abbrev w662836 (I : Ideal (MvPolynomial ι Q)) (x : ι → L) : Prop := I ≤ RingHom.ker (aeval x : MvPolynomial ι Q →ₐ[Q] L)
abbrev w954675 (I : Ideal (MvPolynomial ι Q)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I
abbrev w962158 (I : Ideal (MvPolynomial ι Q)) (Y : Set (ι → Q)) : Prop :=
  ∀ (G : MvPolynomial ι Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0
abbrev v644959 (F : ι → MvPolynomial ι Q) (x : ι → L) : ι → L := fun j => aeval x (F j)
abbrev w944199 {κ : Type} [Fintype κ] (O : ValuationSubring L) (x : κ → L) : O.ValueGroup := Finset.univ.sup fun i => O.valuation (x i)

theorem w662836.ev {x : ι → Q} (h : w662836 I x) (hP : P ∈ I) : eval x P = 0 := h hP
theorem w962158.v509008 (h : w962158 I Y) {e : ℕ} (hP : P.IsHomogeneous e) (h0 : ∀ x ∈ Y, eval x P = 0) : P ∈ I :=
  by_contra fun n => (h P e hP n).elim fun x q => q.2 (h0 x q.1)
theorem w239453 {m : ℕ} (h : P.IsHomogeneous m) (c : L) (x : ι → L) : aeval (c • x) P = c ^ m * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [h.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp [mul_pow]
theorem w083832 (h : ∀ m, homogeneousComponent m P ∈ I) : P ∈ I := sum_homogeneousComponent P ▸ sum_mem fun m _ => h m
theorem w662836.smul (hI : w954675 I) {x : ι → L} (h : w662836 I x) (c : L) : w662836 I (c • x) := fun P hP => w083832 fun m => by
  rw [RingHom.mem_ker, w239453 (homogeneousComponent_isHomogeneous m P), h (hI P hP m), mul_zero]
theorem gen (h : I.IsPrime) : ∃ (K : Type) (_ : Field K) (_ : Algebra Q K) (x : ι → K), ∀ P, aeval x P = 0 ↔ P ∈ I := by
  refine ⟨FractionRing (MvPolynomial ι Q ⧸ I), inferInstance, inferInstance, algebraMap (MvPolynomial ι Q ⧸ I) _ ∘
    fun i => Ideal.Quotient.mk I (X i), fun P => ?_⟩
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), ← Ideal.Quotient.eq_zero_iff_mem]
  have : aeval (fun i => Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mkₐ Q I := algHom_ext fun i => by simp
  rw [this]; rfl

theorem w423360 (φ : Q →ₗ[E] E) (c : Q) {e : Q} (he : e ∈ E) : (φ (c * e) : Q) = φ c * e := by
  have := φ.map_smul ⟨e, he⟩ c
  rw [mul_comm c, mul_comm _ e]
  exact congrArg Subtype.val this
theorem w088624 (E : IntermediateField k Q) : ∃ φ : Q →ₗ[E] E, ∀ a ∈ E, (φ a : Q) = a := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap E Q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E Q).injective)
  exact ⟨φ, fun a ha => congrArg Subtype.val (LinearMap.congr_fun h ⟨a, ha⟩)⟩
def v325187 (φ : Q →ₗ[E] E) (P : MvPolynomial ι Q) : MvPolynomial ι Q :=
  map (algebraMap E Q) (∑ α ∈ P.support, monomial α (φ (P.coeff α)))
theorem w613353 (φ : Q →ₗ[E] E) (P : MvPolynomial ι Q) (α) : (v325187 φ P).coeff α = φ (P.coeff α) := by
  classical
  rw [v325187, coeff_map, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.1 h]
theorem w049726 (φ : Q →ₗ[E] E) (P : MvPolynomial ι Q) {x : ι → Q} (hx : ∀ i, x i ∈ E) : eval x (v325187 φ P) = φ (eval x P) := by
  rw [eval_eq x P, v325187, map_sum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [w423360 _ _ (prod_mem fun i _ => pow_mem (hx i) _), map_monomial, eval_monomial]
  rfl
theorem w440622 (φ : Q →ₗ[E] E) {m : ℕ} (h : P.IsHomogeneous m) : (v325187 φ P).IsHomogeneous m :=
  fun α q => h fun e => q (by rw [w613353, e]; simp)
theorem w294235 (h : ∀ φ : Q →ₗ[E] E, v325187 φ P ∈ I) : P ∈ I := by
  classical
  let b := Module.Basis.ofVectorSpace E Q
  have : P = ∑ a ∈ P.support.biUnion fun α => (b.repr (P.coeff α)).support, C (b a) * v325187 (b.coord a) P := by
    ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, w613353]
    by_cases q : P.coeff α = 0
    · simp [q]
    conv_lhs => rw [← b.linearCombination_repr (P.coeff α), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun α => (b.repr (P.coeff α)).support)
      (mem_support_iff.2 q)) (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [this]
  exact sum_mem fun a _ => I.mul_mem_left _ (h _)
theorem w203819 (hI : w954675 I) (hY : w962158 I Y) (h : ∀ x ∈ Y, w662836 I x ∧ ∀ j, x j ∈ E) (φ : Q →ₗ[E] E) (hP : P ∈ I) : v325187 φ P ∈ I :=
  w083832 fun m => by
    have : homogeneousComponent m (v325187 φ P) = v325187 φ (homogeneousComponent m P) := by
      ext α
      simp only [w613353, coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [this]
    refine hY.v509008 (w440622 φ (homogeneousComponent_isHomogeneous m P)) fun x hx => ?_
    rw [w049726 _ _ (h x hx).2, (h x hx).1.ev (hI P hP m)]
    simp

theorem v570682 (O : ValuationSubring L) (x : ι → L) {β μ ν : O.ValueGroup} (hx : ∀ i, O.valuation (x i) ≤ μ)
    (hβ : ∀ α, O.valuation (algebraMap Q L (P.coeff α)) ≤ β) (hν : ∀ α ∈ P.support, μ ^ ∑ i ∈ α.support, α i ≤ ν) :
    O.valuation (aeval x P) ≤ β * ν := by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun α hα => ?_
  rw [map_mul, map_prod]
  refine mul_le_mul' (hβ α) (le_trans ?_ (hν α hα))
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (hx i) _)
theorem w530251 {κ : Type} [Fintype κ] (O : ValuationSubring L) (x : κ → L) (i) : O.valuation (x i) ≤ w944199 O x :=
  Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem w473120 {κ : Type} [Fintype κ] (O : ValuationSubring L) {x : κ → L} (h : x ≠ 0) : 0 < w944199 O x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact (zero_lt_iff.2 ((map_ne_zero _).2 hi)).trans_le (w530251 O x i)
theorem w281347 {κ : Type} [Fintype κ] (O : ValuationSubring L) {x : κ → L} (h : x ≠ 0) : ∃ m, x m ≠ 0 ∧ w944199 O x = O.valuation (x m) := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 h
  obtain ⟨m, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => O.valuation (x i)
  exact ⟨m, (map_ne_zero O.valuation).1 (e ▸ (w473120 O h).ne'), e⟩
theorem v011502 {κ : Type} (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) {v : κ → L} {a : L} {β : O.ValueGroup}
    (h : a ∈ Submodule.span Q (Set.range v)) (w573381 : ∀ i, O.valuation (v i) ≤ β) : O.valuation a ≤ β := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact w573381 i
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))).trans p

variable [Fintype ι]
theorem v707840 [IsAlgClosed Q] (nd : ∀ x : ι → Q, w662836 I x → v644959 F x = 0 → x = 0) :
    ∃ (N : ι → ℕ) (g : ι → ι → MvPolynomial ι Q), ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I := by
  have (i : ι) : ∃ (N : ℕ) (g : ι → MvPolynomial ι Q), X i ^ N - ∑ j, g j * F j ∈ I := by
    have : X i ∈ (I ⊔ Ideal.span (Set.range F)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := Q), mem_vanishingIdeal_iff]
      intro x hx
      rw [nd x (fun P hP => hx P (Ideal.mem_sup_left hP)) (funext fun j =>
        hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))), aeval_X]
      rfl
    obtain ⟨N, h⟩ := this
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hq
    exact ⟨N, g, by rwa [← e, add_sub_cancel_right]⟩
  choose N g h using this
  exact ⟨N, g, h⟩
theorem v798554 (hI : w954675 I) (hF : ∀ j, (F j).IsHomogeneous δ) {N : ι → ℕ} {g : ι → ι → MvPolynomial ι Q}
    (h : ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I) (O : ValuationSubring L) {β : O.ValueGroup}
    (hβ : ∀ i j α, O.valuation (algebraMap Q L ((g i j).coeff α)) ≤ β) {x : ι → L} (hx : w662836 I x) (h0 : x ≠ 0) :
    w944199 O x ^ δ ≤ β * w944199 O (v644959 F x) := by
  obtain ⟨m, m0, e⟩ := w281347 O h0
  have q : aeval ((x m)⁻¹ • x) _ = 0 := hx.smul hI (x m)⁻¹ (h m)
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, w239453 (hF _), Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ m0, one_pow,
    sub_eq_zero] at q
  rw [e, ← map_pow, ← mul_one (x m ^ δ), q, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [mul_left_comm, ← mul_assoc (x m ^ δ), ← mul_pow, mul_inv_cancel₀ m0, one_pow, one_mul, map_mul]
  refine mul_le_mul' ((v570682 O _ (μ := 1) (fun i => ?_) (hβ m j) fun _ _ => (one_pow _).le).trans_eq (mul_one _)) (w530251 O (v644959 F x) j)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (e ▸ w530251 O x i) zero_le
theorem const [IsAlgClosed Q] {r : L} (h : ∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) → r ∈ O) :
    ∃ c, algebraMap Q L c = r := by
  have h1 : r ∈ (integralClosure (Subring.closure (Set.range (algebraMap Q L))) L).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun O => h O.1 fun c => O.2 ⟨c, rfl⟩
  rw [← RingHom.coe_range, Subring.closure_eq] at h1
  obtain ⟨p, hp, e⟩ := h1
  obtain ⟨q, rfl, -, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts p).2
    (Polynomial.map_surjective _ (algebraMap Q L).rangeRestrict_surjective p)) hp
  have : IsIntegral Q r := ⟨q, hq, by rw [Polynomial.eval₂_map] at e; exact e⟩
  exact minpoly.mem_range_of_degree_eq_one Q r (IsAlgClosed.degree_eq_one_of_irreducible Q (minpoly.irreducible this))
theorem v532100 [IsAlgClosed Q] (hp : I.IsPrime) (hI : w954675 I) (hF : ∀ j, (F j).IsHomogeneous δ) (hF' : ∀ j, (F' j).IsHomogeneous δ)
    (nd : ∀ x : ι → Q, w662836 I x → v644959 F x = 0 → x = 0) (h : ∀ i j, F' i * F j - F' j * F i ∈ I) {l : ι} (hl : F l ∉ I) :
    ∃ c, ∀ j, F' j - C c * F j ∈ I := by
  obtain ⟨K, _, _, x, hx⟩ := gen hp
  obtain ⟨N, g, hg⟩ := v707840 nd
  have w702372 := mt (hx _).1 hl
  have e (j) : aeval x (F' j) = aeval x (F' l) / aeval x (F l) * aeval x (F j) := by
    have := (hx _).2 (h j l)
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    rw [div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ w702372]
  obtain ⟨c, hc⟩ : ∃ c, algebraMap Q K c = aeval x (F' l) / aeval x (F l) := by
    rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨_, by rw [aeval_zero, aeval_zero, ← map_div₀]⟩
    refine const fun O hO => (O.valuation_le_one_iff _).1 ?_
    have o c := (O.valuation_le_one_iff _).2 (hO c)
    obtain ⟨m, m0, q⟩ := w281347 O (x := v644959 F x) fun q => w702372 (congrFun q l)
    have := (v570682 O x (w530251 O x) (fun _ => o _) fun α hα => by rw [← (hF' m).degree_eq_sum_deg_support hα]).trans
      (mul_le_mul_right (v798554 hI hF hg O (fun _ _ _ => o _) (fun P => (hx P).2) h0) _)
    rwa [one_mul, q, e m, map_mul, mul_le_mul_iff_left₀ (zero_lt_iff.2 ((map_ne_zero _).2 m0))] at this
  exact ⟨c, fun j => (hx _).1 (by rw [map_sub, map_mul, aeval_C, hc, e j, sub_self])⟩
theorem v467982 [IsAlgClosed Q] (hp : I.IsPrime) (hI : w954675 I) (hF : ∀ j, (F j).IsHomogeneous δ)
    (nd : ∀ x : ι → Q, w662836 I x → v644959 F x = 0 → x = 0) (hY : w962158 I Y)
    (h : ∀ x ∈ Y, w662836 I x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * v644959 F x j ∈ E) :
    ∃ (c : Q) (F' : ι → MvPolynomial ι Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧
      ∀ j α, (F' j).coeff α ∈ E := by
  by_cases h0 : ∀ j, F j ∈ I
  · exact ⟨1, 0, one_ne_zero, fun j => ⟨isHomogeneous_zero _ _ _, sub_mem (zero_mem _) (I.mul_mem_left _ (h0 j))⟩,
      fun _ _ => zero_mem _⟩
  obtain ⟨l, hl⟩ := not_forall.1 h0
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (w294235 (E := E)) hl)
  obtain ⟨c, hc⟩ := v532100 hp hI hF (fun j => w440622 φ (hF j)) nd (fun i j => hY.v509008
    (((w440622 φ (hF i)).mul (hF j)).sub ((w440622 φ (hF j)).mul (hF i))) fun x hx => by
      obtain ⟨-, p, c, c0, q⟩ := h x hx
      have q : ∀ j, c * eval x (F j) ∈ E := q
      rw [← mul_eq_zero_iff_left c0, map_sub, map_mul, map_mul, w049726 _ _ p, w049726 _ _ p, mul_sub, mul_left_comm,
        mul_left_comm c, ← w423360 _ _ (q _), ← w423360 _ _ (q _), sub_eq_zero]
      congr 2
      ring) hl
  refine ⟨c, _, fun e => hφ (by simpa [e] using hc l), fun j => ⟨w440622 φ (hF j), hc j⟩, fun j α => ?_⟩
  rw [w613353]
  exact (φ _).2
theorem small [IsAlgClosed Q] (hp : I.IsPrime) (hI : w954675 I) (hF : ∀ j, (F j).IsHomogeneous δ)
    (nd : ∀ x : ι → Q, w662836 I x → v644959 F x = 0 → x = 0) (hY : w962158 I Y)
    (h : ∀ x ∈ Y, w662836 I x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * v644959 F x j ∈ E) :
    ∃ (c : Q) (s : Finset Q), c ≠ 0 ∧ (∀ a ∈ s, a ∈ E) ∧ ∀ x : ι → Q, w662836 I x → x ≠ 0 → ∀ O : ValuationSubring Q,
      w944199 O x ^ δ ≤ w944199 O (fun a : s => a.1) * w944199 O (c • v644959 F x) := by
  classical
  obtain ⟨c, F', c0, h1, h2⟩ := v467982 hp hI hF nd hY h
  have e (x : ι → Q) (hx : w662836 I x) : v644959 F' x = c • v644959 F x := funext fun j => by
    simpa [sub_eq_zero, v644959, aeval_eq_eval] using hx.ev (h1 j).2
  obtain ⟨N, g, hg⟩ := v707840 (F := F') fun x hx q => nd x hx ((smul_eq_zero_iff_right c0).1 (e x hx ▸ q))
  obtain ⟨φ, hφ⟩ := w088624 E
  refine ⟨c, Finset.univ.biUnion fun p : ι × ι => (v325187 φ (g p.1 p.2)).coeffs, c0, fun a ha => ?_, fun x hx h0 O => ?_⟩
  · obtain ⟨p, -, q⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    rw [w613353]
    exact (φ _).2
  rw [← e x hx]
  refine v798554 hI (fun j => (h1 j).1) (N := N) (g := fun i j => v325187 φ (g i j)) (fun i => ?_) O (fun i j α => ?_) hx h0
  · convert w203819 hI hY (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) φ (hg i) using 1
    ext α
    simp only [w613353, coeff_sub, coeff_sum, coeff_mul, map_sub, map_sum, AddSubgroupClass.coe_sub,
      AddSubmonoidClass.coe_finsetSum, w423360 _ _ (h2 _ _)]
    rw [hφ]
    rw [coeff_X_pow]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · by_cases q : (v325187 φ (g i j)).coeff α = 0
    · simp [q]
    exact w530251 O (fun a : (Finset.univ.biUnion fun p : ι × ι => (v325187 φ (g p.1 p.2)).coeffs : Finset Q) => a.1)
      ⟨_, Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, coeff_mem_coeffs α q⟩⟩

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']
def w075181 (t : κ → Q) (ψ : κ → MvPolynomial ι Q) : MvPolynomial ι Q := ∑ l, C (t l) * ψ l
omit [Fintype ι] in
theorem w896880 (t : κ → Q) {ψ : κ → MvPolynomial ι Q} (h : ∀ l, (ψ l).IsHomogeneous δ) : (w075181 t ψ).IsHomogeneous δ :=
  .sum _ _ _ fun l _ => (h l).C_mul _
omit [Fintype ι] in
theorem w736598 (t : κ → Q) (ψ : κ → MvPolynomial ι Q) (x : ι → L) : aeval x (w075181 t ψ) = ∑ l, t l • aeval x (ψ l) := by
  simp [w075181, Algebra.smul_def]
omit [Fintype ι] in
theorem w916265 (t : κ → Q) (ψ : κ → MvPolynomial ι Q) (x : ι → Q) : eval x (w075181 t ψ) = t ⬝ᵥ fun l => eval x (ψ l) := by
  simp [w075181, dotProduct]
theorem w592333 (t x : ι → Q) : eval x (w075181 t X) = t ⬝ᵥ x := by simp [w916265]
def w682678 (E : IntermediateField k Q) (v : κ → Q) : Prop := ∃ s, s ≠ 0 ∧ ∀ j, s * v j ∈ E
theorem w517886 [DecidableEq κ] {B : Matrix κ κ Q} (h : B.det ≠ 0) (v : κ → L) (j : κ) :
    v j ∈ Submodule.span Q (Set.range fun a => ∑ l, B a l • v l) := by
  refine (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨B⁻¹ j, ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, B.nonsing_inv_mul h.isUnit]
  simp [Matrix.one_apply]
theorem solve {A : Matrix κ κ' Q} (inj : ∀ v, A *ᵥ v = 0 → v = 0) (hA : ∀ i j, A i j ∈ E) {t : κ' → Q} (h : ∀ i, (A *ᵥ t) i ∈ E)
    (j : κ') : t j ∈ E := by
  obtain ⟨φ, hφ⟩ := w088624 E
  have := inj (t - fun j => (φ (t j) : Q)) (funext fun i => by
    rw [mulVec_sub, Pi.sub_apply, ← hφ _ (h i)]
    simp only [mulVec, dotProduct, map_sum, AddSubmonoidClass.coe_finsetSum, mul_comm (A _ _), w423360 _ _ (hA _ _), sub_self]
    rfl)
  rw [congrFun (sub_eq_zero.1 this) j]
  exact (φ _).2
theorem v761929 {A : Matrix κ κ' Q} (inj : ∀ v, A *ᵥ v = 0 → v = 0) (hA : ∀ j, w682678 E fun i => A i j) {t : κ' → Q}
    (ht : ∀ j, t j ≠ 0 ∧ t j ∈ E) (h : w682678 E (A *ᵥ t)) : w682678 E (Function.uncurry A) := by
  choose r w575353 hr using hA
  obtain ⟨s, s0, h⟩ := h
  have e (v : κ' → Q) : (of fun i j => r j * A i j) *ᵥ v = A *ᵥ (r * v) := funext fun i => Finset.sum_congr rfl fun j _ => by
    simp only [of_apply, Pi.mul_apply]; ring
  have := solve (A := of fun i j => r j * A i j) (fun v q => funext fun j =>
    (mul_eq_zero.1 (congrFun (inj _ (e v ▸ q)) j)).resolve_left (w575353 j)) (fun i j => hr j i) (t := fun j => (r j)⁻¹ * (s * t j)) fun i => by
      rw [e, show (r * fun j => (r j)⁻¹ * (s * t j)) = s • t from funext fun j => mul_inv_cancel_left₀ (w575353 j) _, mulVec_smul]
      exact h i
  refine ⟨s, s0, fun p => ?_⟩
  convert div_mem (mul_mem (hr p.2 p.1) (this p.2)) (ht p.2).2 using 1
  have := w575353 p.2
  have := (ht p.2).1
  change s * A p.1 p.2 = _
  field_simp
theorem w339529 {A : Matrix κ κ' Q} (inj : ∀ v, A *ᵥ v = 0 → v = 0) {s r : Q} (s0 : s ≠ 0) (hA : ∀ p, s * Function.uncurry A p ∈ E)
    {t : κ' → Q} (h : ∀ i, r * (A *ᵥ t) i ∈ E) (j : κ') : s⁻¹ * r * t j ∈ E :=
  solve (A := s • A) (fun v q => inj v ((smul_eq_zero_iff_right s0).1 (smul_mulVec s A v ▸ q))) (fun i j => hA (i, j))
    (t := (s⁻¹ * r) • t) (fun i => by rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel_left₀ s0]; exact h i) j
theorem v737671 [DecidableEq ι] {x : ι → L} (hx : ∀ P, aeval x P = 0 ↔ P ∈ I) {ψ : κ → MvPolynomial ι Q} {χ : κ' → MvPolynomial ι Q}
    {e e' : ℕ} (hψ : ∀ a, (ψ a).IsHomogeneous e) (hχ : ∀ l, (χ l).IsHomogeneous e')
    (h1 : ∀ i a, x i * aeval x (ψ a) ∈ Submodule.span Q (Set.range fun l => aeval x (χ l)))
    (h2 : ∀ G H : MvPolynomial ι Q, (∀ a, aeval x G / aeval x H * aeval x (ψ a) ∈
      Submodule.span Q (Set.range fun l => aeval x (χ l))) → aeval x G / aeval x H ∈ Submodule.span Q (Set.range x))
    (h3 : ∀ G ∈ I, G.IsHomogeneous 1 → G = 0) (hY : w962158 I Y)
    (h : ∀ z ∈ Y, w662836 I z ∧ (∃ a, eval z (ψ a) ≠ 0) ∧ (w682678 E fun a => eval z (ψ a)) ∧ w682678 E fun l => eval z (χ l)) :
    ∃ N T : Matrix ι ι Q, T * N = 1 ∧ (∀ j, ∃ z ∈ Y, ∃ s : Q, s ≠ 0 ∧ N.col j = s • z) ∧ (∀ z ∈ Y, w682678 E (T *ᵥ z)) ∧
      ∃ z ∈ Y, ∀ j, (T *ᵥ z) j ≠ 0 := by
  choose! p p0 hp using fun z hz => (h z hz).2.2.1
  choose! q q0 hq using fun z hz => (h z hz).2.2.2
  obtain ⟨φ, hφ⟩ := w088624 E
  have l1 (t : ι → Q) := w896880 t (isHomogeneous_X Q)
  have w702372 (t : ι → Q) (ht : w075181 t X ∈ I) (z) : t ⬝ᵥ z = 0 := by rw [← w592333, h3 _ ht (l1 t), map_zero]
  let w (z : ι → Q) := (q z / p z) • z
  have w006465 (t : ι → Q) : ∃ t', ∀ z ∈ Y, (φ (t ⬝ᵥ w z) : Q) = t' ⬝ᵥ w z := by
    have (a : κ) : ∃ c : κ' → Q, ∑ l, c l • aeval x (χ l) = aeval x (w075181 t X * ψ a) := (Submodule.mem_span_range_iff_exists_fun Q).1 (by
      rw [map_mul, w736598, Finset.sum_mul]
      exact sum_mem fun i _ => by rw [smul_mul_assoc, aeval_X]; exact Submodule.smul_mem _ _ (h1 i a))
    choose c hc using this
    let H (a) := w075181 (fun l => (φ (c a l) : Q)) χ
    have e2 (z) (hz : z ∈ Y) (a) : φ (t ⬝ᵥ w z) * (p z * eval z (ψ a)) = q z * eval z (H a) := by
      have e1 := (h z hz).1.ev ((hx (w075181 t X * ψ a - w075181 (c a) χ)).1 (by rw [map_sub, w736598 (c a), hc, sub_self]))
      rw [map_sub, map_mul, w592333, w916265, sub_eq_zero] at e1
      rw [← w423360 _ _ (hp z hz a), dotProduct_smul, smul_eq_mul, mul_mul_mul_comm, div_mul_cancel₀ _ (p0 z hz), e1, w916265]
      simp only [dotProduct, Finset.mul_sum, mul_left_comm (q z), map_sum, AddSubmonoidClass.coe_finsetSum, w423360 _ _ (hq z hz _)]
    obtain ⟨z₀, hz₀, -⟩ := hY 1 0 (isHomogeneous_one _ _) fun o => by simpa using (hx 1).2 o
    obtain ⟨b, hb⟩ := (h z₀ hz₀).2.1
    have w277002 : aeval x (ψ b) ≠ 0 := fun o => hb ((h z₀ hz₀).1.ev ((hx _).1 o))
    have w694113 (a) : aeval x (H b) / aeval x (ψ b) * aeval x (ψ a) = aeval x (H a) := by
      have := (hx _).2 (hY.v509008 (((w896880 _ hχ).mul (hψ a)).sub ((w896880 _ hχ).mul (hψ b)) : (H b * ψ a - H a * ψ b).IsHomogeneous _)
        fun z hz => by
          rw [← mul_eq_zero_iff_left (q0 z hz), map_sub, map_mul, map_mul]
          linear_combination eval z (ψ b) * e2 z hz a - eval z (ψ a) * e2 z hz b)
      rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      rw [div_mul_eq_mul_div, this, mul_div_cancel_right₀ _ w277002]
    obtain ⟨t', ht⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (h2 (H b) (ψ b) fun a => by
      rw [w694113, w736598]
      exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    refine ⟨t', fun z hz => ?_⟩
    obtain ⟨a, ha⟩ := (h z hz).2.1
    have w033666 := (h z hz).1.ev ((hx (w075181 t' X * ψ a - H a)).1 (by
      rw [map_sub, map_mul, ← w694113 a, ← ht, w736598 t']; simp))
    rw [map_sub, map_mul, w592333, sub_eq_zero] at w033666
    refine mul_right_cancel₀ (mul_ne_zero (p0 z hz) ha) ?_
    rw [e2 z hz, dotProduct_smul, smul_eq_mul, mul_mul_mul_comm, div_mul_cancel₀ _ (p0 z hz), w033666]
  have top : Submodule.span Q (w '' Y) = ⊤ := by_contra fun n => by
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e (z) : f z = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ z := by
      rw [f.pi_apply_eq_sum_univ z, dotProduct_comm]; rfl
    refine w085608 (LinearMap.ext fun z => (e z).trans (w702372 _ (hY.v509008 (l1 _) fun y hy => ?_) z))
    have : f (w y) = 0 := hf (Submodule.subset_span ⟨y, hy, rfl⟩)
    rwa [map_smul, smul_eq_zero_iff_right (div_ne_zero (q0 y hy) (p0 y hy)), e, ← w592333] at this
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq Q (w '' Y)
  let ε := Fintype.equivFinOfCardEq (α := ι) (n := Module.finrank Q (Submodule.span Q (w '' Y))) (by rw [top]; simp)
  let N : Matrix ι ι Q := of fun i j => f (ε j) i
  have u : IsUnit N.det := N.isUnit_iff_isUnit_det.1 (linearIndependent_cols_iff_isUnit.1 (f2.comp ε ε.injective))
  have u1 := N.nonsing_inv_mul u
  refine ⟨N, N⁻¹, u1, fun j => ?_, fun z hz => ⟨_, div_ne_zero (q0 z hz) (p0 z hz), fun j => ?_⟩, ?_⟩
  · obtain ⟨z, hz, e⟩ := f1 (ε j)
    exact ⟨z, hz, _, div_ne_zero (q0 z hz) (p0 z hz), e.symm⟩
  · obtain ⟨t', ht⟩ := w006465 (N⁻¹ j)
    have : t' ᵥ* N = N⁻¹ j ᵥ* N := funext fun l => by
      obtain ⟨y, hy, e⟩ := f1 (ε l)
      have := ht y hy
      rw [e] at this
      refine this.symm.trans (hφ _ ?_)
      rw [show N⁻¹ j ⬝ᵥ f (ε l) = (N⁻¹ * N) j l from rfl, u1, Matrix.one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    have : t' = N⁻¹ j := by simpa [N.mul_nonsing_inv u] using congrArg (· ᵥ* N⁻¹) this
    have e := ht z hz
    rw [this, dotProduct_smul _ _ z] at e
    exact (e ▸ (φ _).2 : (q z / p z) • (N⁻¹ j ⬝ᵥ z) ∈ E)
  · obtain ⟨z, hz, e⟩ := hY _ _ (.prod Finset.univ _ _ fun j _ => l1 (N⁻¹ j)) fun o => by
      rw [← hx, map_prod, Finset.prod_eq_zero_iff] at o
      obtain ⟨j, -, o⟩ := o
      have : (N⁻¹ * N) j j = 0 := w702372 _ ((hx _).1 o) _
      simp [u1] at this
    rw [map_prod, Finset.prod_ne_zero_iff] at e
    exact ⟨z, hz, fun j => (w592333 (N⁻¹ j) z).symm.trans_ne (e j (Finset.mem_univ j))⟩
end

def w582664 (T : Matrix ι ι Q) : MvPolynomial ι Q →ₐ[Q] MvPolynomial ι Q := aeval fun i => w075181 (T i) X
theorem w037022 (T : Matrix ι ι Q) (z : ι → Q) (P : MvPolynomial ι Q) : eval z (w582664 T P) = eval (T *ᵥ z) P :=
  AlgHom.congr_fun (algHom_ext (f := (aeval z).comp (w582664 T)) (g := aeval (T *ᵥ z)) fun i => by
    rw [AlgHom.comp_apply, w582664, aeval_X, aeval_X]; exact w592333 _ _) P
theorem w743929 (T : Matrix ι ι Q) (h : P.IsHomogeneous δ) : (w582664 T P).IsHomogeneous δ :=
  one_mul δ ▸ h.aeval _ fun i => w896880 (T i) (isHomogeneous_X Q)
theorem w084220 (T : Matrix ι ι Q) (hI : w954675 I) : w954675 (I.comap (w582664 T)) := fun P hP m => by
  have := hI _ hP m
  rw [← sum_homogeneousComponent P, map_sum, map_sum] at this
  simp only [homogeneousComponent_of_mem (w743929 T (homogeneousComponent_isHomogeneous _ P)), Finset.sum_ite_eq] at this
  split_ifs at this with h
  · exact this
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using h)]
    exact zero_mem _
theorem w582571 [IsAlgClosed Q] [DecidableEq ι] (hp : I.IsPrime) (hI : w954675 I) (hF : ∀ j, (F j).IsHomogeneous δ)
    (nd : ∀ x : ι → Q, w662836 I x → v644959 F x = 0 → x = 0) (hY : w962158 I Y) {N T : Matrix ι ι Q} (u : T * N = 1)
    (h : ∀ x ∈ Y, w662836 I x ∧ w682678 E (T *ᵥ x) ∧ w682678 E (T *ᵥ v644959 F x)) :
    ∃ (c : Q) (s : Finset Q), c ≠ 0 ∧ (∀ a ∈ s, a ∈ E) ∧ ∀ x : ι → Q, w662836 I x → x ≠ 0 → ∀ O : ValuationSubring Q,
      w944199 O (T *ᵥ x) ^ δ ≤ w944199 O (fun a : s => a.1) * w944199 O (c • T *ᵥ v644959 F x) := by
  have u1 (z) : T *ᵥ N *ᵥ z = z := by rw [mulVec_mulVec, u, one_mulVec]
  have w780697 (z) : N *ᵥ T *ᵥ z = z := by rw [mulVec_mulVec, mul_eq_one_comm.1 u, one_mulVec]
  have e (y : ι → Q) : v644959 (fun j => w582664 N (w075181 (T j) F)) y = T *ᵥ v644959 F (N *ᵥ y) := funext fun j => (w037022 _ _ _).trans (w916265 _ _ _)
  have o (x : ι → Q) (hx : w662836 I x) : w662836 (I.comap (w582664 T)) (T *ᵥ x) := fun P hP => (w037022 T x P).symm.trans (hx hP)
  obtain ⟨c, s, c0, h1, h2⟩ := small (E := E) (Y := {y | ∃ x ∈ Y, ∃ s : Q, s ≠ 0 ∧ y = s • T *ᵥ x ∧ ∀ j, y j ∈ E})
    (Ideal.comap_isPrime (w582664 T) I) (w084220 T hI) (fun j => w743929 N (w896880 (T j) hF)) (fun y hy q => by
      rw [← u1 y, nd (N *ᵥ y) (fun P hP => (w037022 N y P).symm.trans (hy (by
        rwa [Ideal.mem_comap, show w582664 T (w582664 N P) = P from MvPolynomial.funext fun z => by rw [w037022, w037022, w780697]])))
        (by rw [← w780697 (v644959 F _), ← e, q, mulVec_zero]), mulVec_zero]) (fun G m hG n => by
      obtain ⟨x, hx, q⟩ := hY _ _ (w743929 T hG) n
      obtain ⟨s, s0, hs⟩ := (h x hx).2.1
      exact ⟨_, ⟨x, hx, s, s0, rfl, hs⟩, (w239453 hG s _).trans_ne (mul_ne_zero (pow_ne_zero _ s0) (w037022 T x G ▸ q))⟩) (by
      rintro _ ⟨x, hx, s, s0, rfl, hs⟩
      obtain ⟨r, w575353, hr⟩ := (h x hx).2.2
      refine ⟨(o x (h x hx).1).smul (w084220 T hI) s, hs, r / s ^ δ, div_ne_zero w575353 (pow_ne_zero _ s0), fun j => ?_⟩
      rw [e, mulVec_smul, w780697, show v644959 F (s • x) = s ^ δ • v644959 F x from funext fun j => w239453 (hF j) s x, mulVec_smul, Pi.smul_apply,
        smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ s0)]
      exact hr j)
  refine ⟨c, s, c0, h1, fun x hx h0 O => ?_⟩
  have := h2 _ (o x hx) (fun q => h0 (by rw [← w780697 x, q, mulVec_zero])) O
  rwa [e, w780697] at this

section
variable {Ω κ κ' : Type} [Field Ω] [Algebra Ω Q] [Fintype κ] [Fintype κ']
omit [Fintype ι] in
theorem w589363 {x : ι → L} (hx : ∀ P, aeval x P = 0 ↔ P ∈ I) {f : κ → MvPolynomial ι Ω} {g : MvPolynomial ι Ω}
    (h : Ideal.Quotient.mk (I.comap (map (algebraMap Ω Q))) g ∈
      Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk (I.comap (map (algebraMap Ω Q))) (f j))) :
    aeval x (map (algebraMap Ω Q) g) ∈ Submodule.span Q (Set.range fun j => aeval x (map (algebraMap Ω Q) (f j))) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 h
  have : w075181 c f - g ∈ I.comap (map (algebraMap Ω Q)) := Ideal.Quotient.eq.1 (by
    rw [← hc, w075181, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [C_mul']; rfl)
  refine (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨fun j => algebraMap Ω Q (c j), ?_⟩
  have := (hx _).2 this
  simp only [w075181, map_sub, map_sum, map_mul, map_C, aeval_C, sub_eq_zero] at this
  simpa only [Algebra.smul_def] using this
theorem v179057 [DecidableEq ι] [DecidableEq κ] [DecidableEq κ'] (hp : I.IsPrime) (h3 : ∀ G ∈ I, G.IsHomogeneous 1 → G = 0)
    (w619158 : ∀ (L : Type) [Field L] [Algebra Q L] (x : ι → L), RingHom.ker (aeval x : MvPolynomial ι Q →ₐ[Q] L) = I →
      ∀ a ∈ IntermediateField.adjoin Q (Set.range x), (∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) →
        O.valuation a ≤ w944199 O x) → a ∈ Submodule.span Q (Set.range x))
    {f : κ → MvPolynomial ι Ω} {g : κ' → MvPolynomial ι Ω} {e e' : ℕ} (hf : ∀ a, (f a).IsHomogeneous e)
    (hg : ∀ l, (g l).IsHomogeneous e')
    (mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk (I.comap (map (algebraMap Ω Q))) (g j)) = Submodule.span Ω
      (Set.range fun p : ι × κ => Ideal.Quotient.mk (I.comap (map (algebraMap Ω Q))) (X p.1 * f p.2)))
    {A : Matrix κ κ Q} {B : Matrix κ' κ' Q} (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hY : w962158 I Y)
    (h : ∀ z ∈ Y, w662836 I z ∧ (∃ j, aeval z (f j) ≠ 0) ∧ w682678 E (A *ᵥ fun j => aeval z (f j)) ∧ w682678 E (B *ᵥ fun j => aeval z (g j))) :
    ∃ N T : Matrix ι ι Q, T * N = 1 ∧ (∀ j, ∃ z ∈ Y, ∃ s : Q, s ≠ 0 ∧ N.col j = s • z) ∧ (∀ z ∈ Y, w682678 E (T *ᵥ z)) ∧
      ∃ z ∈ Y, ∀ j, (T *ᵥ z) j ≠ 0 := by
  obtain ⟨L, _, _, x, hx⟩ := gen hp
  have h' : ∀ z ∈ Y, w662836 I z ∧ (∃ a, eval z (w075181 (A a) fun j => map (algebraMap Ω Q) (f j)) ≠ 0) ∧
      (w682678 E fun a => eval z (w075181 (A a) fun j => map (algebraMap Ω Q) (f j))) ∧
      w682678 E fun a => eval z (w075181 (B a) fun j => map (algebraMap Ω Q) (g j)) := fun z hz => by
    simp only [w916265, eval_map, ← aeval_def]
    exact ⟨(h z hz).1, Function.ne_iff.1 (mt (eq_zero_of_mulVec_eq_zero hA) (Function.ne_iff.2 (h z hz).2.1)), (h z hz).2.2⟩
  refine v737671 hx (fun a => w896880 _ fun j => (hf j).map _) (fun a => w896880 _ fun j => (hg j).map _) (fun i a => ?_)
    (fun G H q => ?_) h3 hY h'
  · simp only [w736598, Finset.mul_sum, mul_smul_comm]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.span_le.2 (Set.range_subset_iff.2 (w517886 hB _)) ?_)
    simpa only [map_mul, map_X, aeval_X] using w589363 hx (g := X i * f j) (mul.ge (Submodule.subset_span ⟨(i, j), rfl⟩))
  have m (G : MvPolynomial ι Q) : aeval x G ∈ IntermediateField.adjoin Q (Set.range x) :=
    IntermediateField.algebra_adjoin_le_adjoin _ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩)
  refine w619158 L x (Ideal.ext hx) _ (div_mem (m G) (m H)) fun O hO => ?_
  obtain ⟨z, hz, -⟩ := hY 1 0 (isHomogeneous_one _ _) hp.one_notMem
  obtain ⟨b, hb⟩ := (h' z hz).2.1
  obtain ⟨a, a0, e⟩ := w281347 O (x := fun a => aeval x (w075181 (A a) fun j => map (algebraMap Ω Q) (f j)))
    fun o => hb ((h z hz).1.ev ((hx _).1 (congrFun o b)))
  refine le_of_mul_le_mul_right ?_ (zero_lt_iff.2 ((map_ne_zero O.valuation).2 a0))
  rw [← map_mul, ← e]
  refine v011502 O hO (q a) fun l => v011502 O hO ((Submodule.mem_span_range_iff_exists_fun Q).2 ⟨_, (w736598 _ _ _).symm⟩)
    fun j => v011502 O hO (w589363 hx (mul.le (Submodule.subset_span ⟨j, rfl⟩))) fun p => ?_
  simp only [map_mul, map_X, aeval_X, w736598]
  exact mul_le_mul' (w530251 O x _) (v011502 O hO (w517886 hA (fun j => aeval x (map (algebraMap Ω Q) (f j))) _) (w530251 O _))
omit [Algebra Q L] in
theorem w379462 (O : ValuationSubring L) (T : Matrix κ κ' L) (x : κ' → L) :
    w944199 O (T *ᵥ x) ≤ w944199 O (Function.uncurry T) * w944199 O x := Finset.sup_le fun i _ => Valuation.map_sum_le _ fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul' (w530251 O (Function.uncurry T) (i, j)) (w530251 O x j))
end

end
end w740347.v879065
