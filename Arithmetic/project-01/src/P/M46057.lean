import P.M69038

set_option autoImplicit false
namespace w803620.w186228
open MvPolynomial Set IntermediateField w740347.w196953.J w955610

theorem w596958 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {e₁ e₂ w X B J g A₁ A₂ A₃ : Γ} {m a : ℕ} (h : g ≤ X ^ a * J ^ m) (h₁ : e₁ ≤ A₁)
    (h₁' : e₁ * X ≤ A₁) (h₂ : e₂ ≤ A₂) (h₂' : e₂ * B ≤ A₂) (h₃ : w ≤ A₃) (h₃' : w * J ≤ A₃) :
    (e₁ * e₂ * w) ^ (m + a + 1) * g * B ≤ (A₁ * A₂ * A₃) ^ (m + a + 1) :=
  calc (e₁ * e₂ * w) ^ (m + a + 1) * g * B ≤ (e₁ * e₂ * w) ^ (m + a + 1) * (X ^ a * J ^ m) * B := by gcongr
    _ = (e₁ * e₂ * (w * J)) ^ m * (e₁ * X * e₂ * w) ^ a * (e₁ * (e₂ * B) * w) := by
      simp only [mul_pow, pow_add, pow_one]
      ac_rfl
    _ ≤ (A₁ * A₂ * A₃) ^ m * (A₁ * A₂ * A₃) ^ a * (A₁ * A₂ * A₃) :=
      mul_le_mul' (mul_le_mul' (pow_le_pow_left' (mul_le_mul' (mul_le_mul' h₁ h₂) h₃') _)
        (pow_le_pow_left' (mul_le_mul' (mul_le_mul' h₁' h₂) h₃) _)) (mul_le_mul' (mul_le_mul' h₁ h₂') h₃)
    _ = _ := by rw [pow_add, pow_add, pow_one]

theorem w112052 {K R : Type} [Field K] [Field R] [Algebra K R] [FiniteDimensional K R] [Algebra.IsSeparable K R] (O₁ : ValuationSubring R) (h : R)
    (H : ∀ O : ValuationSubring R, (O.valuation.comap (algebraMap K R)).IsEquiv (O₁.valuation.comap (algebraMap K R)) → h ∈ O) :
    algebraMap K R (Algebra.trace K R h) ∈ O₁ := by
  obtain ⟨O', e⟩ := w451013 (algebraMap R (AlgebraicClosure R)) O₁.valuation
  have m : ∀ a, algebraMap R (AlgebraicClosure R) a ∈ O' ↔ a ∈ O₁ := fun a => by
    rw [← O'.valuation_le_one_iff, ← O₁.valuation_le_one_iff]
    exact e.le_one_iff_le_one
  rw [← m, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings (AlgebraicClosure R)]
  refine sum_mem fun s _ => H (O'.comap (s : R →+* AlgebraicClosure R)) (Valuation.isEquiv_iff_val_le_one.2 fun {a} => ?_)
  rw [Valuation.comap_apply, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap, ← m, ← IsScalarTower.algebraMap_apply, RingHom.coe_coe, s.commutes]

variable {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] {y : κ → R} {π : MvPolynomial κ Ω} {O : ValuationSubring R} {i : κ}

def w682678 (y : κ → R) (π : MvPolynomial κ Ω) (O : ValuationSubring R) : Prop := (∀ a : MvPolynomial κ Ω, O.valuation (aeval y a) ≤ 1) ∧
  O.valuation (aeval y π) < 1 ∧ ∀ a, ¬π ∣ a → O.valuation (aeval y a) = 1

theorem w932147 (E : IntermediateField Ω R) [FiniteDimensional E R] [Algebra.IsSeparable E R] (m : ∀ j, y j ∈ E) (w465623 : AlgebraicIndependent Ω y)
    (p : Prime π) (h : R) (H : ∀ O, w682678 y π O → h ∈ O) : ∃ O, w682678 y π O ∧ (Algebra.trace E R h : R) ∈ O := by
  obtain ⟨O₁, q⟩ := w609828 (f := ((aeval y : MvPolynomial κ Ω →ₐ[Ω] R) : MvPolynomial κ Ω →+* R))
    (by rw [RingHom.coe_coe]; exact algebraicIndependent_iff_injective_aeval.1 w465623) p
  simp only [RingHom.coe_coe] at q
  have a : ∀ P : MvPolynomial κ Ω, aeval y P ∈ E := fun P =>
    Algebra.adjoin_le (S := E.toSubalgebra) (range_subset_iff.2 m) ((Algebra.adjoin_range_eq_range_aeval Ω y).ge ⟨P, rfl⟩)
  have t : ∀ (O : ValuationSubring R) (P : MvPolynomial κ Ω),
      O.valuation (aeval y P) = O.valuation.comap (algebraMap E R) ⟨_, a P⟩ := fun O P => by
    rw [Valuation.comap_apply, IntermediateField.algebraMap_apply]
  refine ⟨O₁, q, ?_⟩
  rw [← IntermediateField.algebraMap_apply]
  refine w112052 O₁ h fun O e => H O ⟨fun P => ?_, ?_, fun P n => ?_⟩
  · rw [t, e.le_one_iff_le_one, ← t]
    exact q.1 P
  · rw [t, e.lt_one_iff_lt_one, ← t]
    exact q.2.1
  · rw [t, e.eq_one_iff_eq_one, ← t]
    exact q.2.2 P n

theorem w418427 (w465623 : AlgebraicIndependent Ω y) {f : R} (m : f ∈ adjoin Ω (range y)) : ∃ P Q : MvPolynomial κ Ω, Q ≠ 0 ∧
    f * aeval y Q = aeval y P ∧ ∀ π O, Prime π → w682678 y π O → f ∈ O → ¬π ∣ Q := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 m
  by_cases z : s = 0
  · exact ⟨0, 1, one_ne_zero, by simp [z], fun π _ p _ _ => p.not_dvd_one⟩
  obtain ⟨a, b, c, h, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors s z r
  have n : ∀ P : MvPolynomial κ Ω, P ≠ 0 → aeval y P ≠ 0 := fun P n e => n (algebraicIndependent_iff.1 w465623 P e)
  have e : aeval y (c * b) / aeval y (c * a) * aeval y a = aeval y b := by
    rw [map_mul, map_mul, mul_div_mul_left _ _ (n c (left_ne_zero_of_mul z)), div_mul_cancel₀ _ (n a (right_ne_zero_of_mul z))]
  refine ⟨b, a, right_ne_zero_of_mul z, e, fun π O p q o d => ?_⟩
  have l := q.2.2 b fun d' => p.not_isUnit (h d d')
  obtain ⟨t, ht⟩ := d
  rw [← e, map_mul] at l
  refine ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o)).trans_lt ?_).ne l
  rw [ht, map_mul, map_mul]
  exact (mul_le_of_le_one_right' (q.1 t)).trans_lt q.2.1

theorem v185148 [Finite κ] (w465623 : AlgebraicIndependent Ω y) {f : R} (m : f ∈ adjoin Ω (range y))
    (h : ∀ π : MvPolynomial κ Ω, Prime π → ∃ O, w682678 y π O ∧ f ∈ O) : ∃ Q : MvPolynomial κ Ω, aeval y Q = f := by
  obtain ⟨P, Q, z, e, r⟩ := w418427 w465623 m
  obtain ⟨Q', u⟩ := IsUnit.exists_right_inv (a := Q) (by_contra fun n => by
    obtain ⟨π, p, d⟩ := WfDvdMonoid.exists_irreducible_factor n z
    obtain ⟨O, q, o⟩ := h π p.prime
    exact r π O p.prime q o d)
  exact ⟨P * Q', by rw [map_mul, ← e, mul_assoc, ← map_mul, u, map_one, mul_one]⟩

theorem w682678.v456095 (q : w682678 y π O) (v : i ∈ π.vars) (P : MvPolynomial κ Ω) (z : P ≠ 0) (n : i ∉ P.vars) : O.valuation (aeval y P) = 1 := by
  refine q.2.2 P ?_
  rintro ⟨t, rfl⟩
  rw [mem_vars_iff_degreeOf_ne_zero] at n v
  rw [degreeOf_mul_eq (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at n
  omega

theorem v957260 (g : 1 < O.valuation (y i)) (q : ∀ P : MvPolynomial κ Ω, P ≠ 0 → i ∉ P.vars → O.valuation (aeval y P) = 1) (Q : MvPolynomial κ Ω)
    {N : ℕ} (h : O.valuation (aeval y Q) ≤ O.valuation (y i) ^ N) : degreeOf i Q ≤ N := by
  have ex : ∃ p : Polynomial (MvPolynomial {j // j ≠ i} Ω), p.eval₂ (rename Subtype.val).toRingHom (X i) = Q := by
    clear h
    induction Q using MvPolynomial.induction_on with
    | C a => exact ⟨.C (C a), by simp⟩
    | add p q hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨p + q, Polynomial.eval₂_add _ _⟩
    | mul_X p j hp =>
      obtain ⟨p, rfl⟩ := hp
      by_cases e : j = i
      · exact ⟨p * .X, by rw [e, Polynomial.eval₂_mul_X]⟩
      · exact ⟨p * .C (X ⟨j, e⟩), by simp⟩
  obtain ⟨p, rfl⟩ := ex
  have w733006 : ∀ a : MvPolynomial {j // j ≠ i} Ω, i ∉ (rename Subtype.val a).vars := fun a m => by
    obtain ⟨j, -, e⟩ := mem_vars_rename _ _ m
    exact j.2 e
  have u : ∀ a : MvPolynomial {j // j ≠ i} Ω, a ≠ 0 → O.valuation (aeval y (rename Subtype.val a)) = 1 := fun a z =>
    q _ (fun e => z (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) (w733006 a)
  by_cases z : p = 0
  · simp [z]
  rw [Polynomial.eval₂_eq_sum_range] at h ⊢
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_pow, aeval_X] at h ⊢
  have top : O.valuation (aeval y (rename Subtype.val (p.coeff p.natDegree)) * y i ^ p.natDegree) = O.valuation (y i) ^ p.natDegree := by
    rw [map_mul, map_pow, u (p.coeff p.natDegree) (Polynomial.leadingCoeff_ne_zero.2 z), one_mul]
  rw [Valuation.map_sum_eq_of_lt (j := p.natDegree) _ (Finset.self_mem_range_succ _), top, pow_le_pow_iff_right₀ g] at h
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n m => (degreeOf_mul_le _ _ _).trans ?_)
    rw [degreeOf_X_self_pow, not_not.1 (mt mem_vars_iff_degreeOf_ne_zero.2 (w733006 _))]
    have := Finset.mem_range.1 m
    omega
  · intro n m
    have l : n < p.natDegree := by
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at m
      omega
    rw [top, map_mul, map_pow]
    refine (mul_le_of_le_one_left' ?_).trans_lt (pow_lt_pow_right₀ g l)
    by_cases c : p.coeff n = 0
    · simp [c]
    · exact (u _ c).le

theorem w673750 [Fintype κ] {Q : MvPolynomial κ Ω} {N : ℕ} (h : ∀ i, degreeOf i Q ≤ N) : Q.totalDegree ≤ Fintype.card κ * N := by
  refine Finset.sup_le fun s m => ?_
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (monomial_le_degreeOf i m).trans (h i)

theorem den (tb : IsTranscendenceBasis Ω y) (s : Finset R) : ∃ d : MvPolynomial κ Ω, aeval y d ≠ 0 ∧
    ∀ π O, w682678 y π O → ¬π ∣ d → ∀ a ∈ s, a ∈ O := by
  have := tb.isAlgebraic
  obtain ⟨⟨_, m⟩, z, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin Ω (range y)) s
  obtain ⟨d, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval Ω y).le m
  refine ⟨d, fun e => z (Subtype.ext e), fun π O q n a ha => ?_⟩
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((h a ha).map_of_comp_eq (T := O) (U := R)
    ((algebraMap (Algebra.adjoin Ω (range y)) R).codRestrict O fun b => by
      obtain ⟨P, e⟩ := (Algebra.adjoin_range_eq_range_aeval Ω y).le b.2
      exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation e).symm.trans_le (q.1 P))) (RingHom.id R) rfl)
  have l : O.valuation (aeval y d * a) ≤ 1 := (congrArg O.valuation hc).symm.trans_le (O.valuation_le_one c)
  rwa [map_mul, q.2.2 d n, one_mul, O.valuation_le_one_iff] at l

variable [Fintype κ] [DecidableEq κ] {D : κ → Derivation Ω R R}

theorem w359445 (tb : IsTranscendenceBasis Ω y) (i : κ) : IsTranscendenceBasis Ω (Function.update y i (y i)⁻¹) ∧
    ∀ j, Function.update y i (y i)⁻¹ j ∈ adjoin Ω (range y) := by
  have m : ∀ (y : κ → R) j, Function.update y i (y i)⁻¹ j ∈ adjoin Ω (range y) := fun y j => by
    by_cases e : j = i
    · rw [e, Function.update_self]
      exact inv_mem (subset_adjoin _ _ ⟨i, rfl⟩)
    · rw [Function.update_of_ne e]
      exact subset_adjoin _ _ ⟨j, rfl⟩
  have e : adjoin Ω (range (Function.update y i (y i)⁻¹)) = adjoin Ω (range y) :=
    le_antisymm (adjoin_le_iff.2 (range_subset_iff.2 (m y))) (adjoin_le_iff.2 (range_subset_iff.2 fun j => by
      simpa using m (Function.update y i (y i)⁻¹) j))
  have : Algebra.IsAlgebraic (Algebra.adjoin Ω (range (Function.update y i (y i)⁻¹))) R :=
    isAlgebraic_adjoin_iff_top.1 (by rw [e]; exact tb.isAlgebraic_field)
  exact ⟨Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω _ tb.cardinalMk_eq_trdeg.le, m y⟩

omit [Fintype κ] in
theorem w088629 (f : ∀ a b, D a (y b) = if a = b then 1 else 0) (a : κ) (P : MvPolynomial κ Ω) :
    ∃ P' : MvPolynomial κ Ω, D a (aeval y P) = aeval y P' := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by rw [map_add, map_add, map_add, hp, hq]⟩
  | mul_X p j hp =>
    obtain ⟨p', hp⟩ := hp
    refine ⟨p * (if a = j then 1 else 0) + X j * p', ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, hp, f]
    split_ifs <;> simp

theorem w132479 {z : κ → R} (h : ∀ a b, O.valuation (D a (z b)) ≤ 1) : O.valuation (w707046 D z) ≤ 1 :=
  w597286 z fun _ => Finset.prod_le_one' fun _ _ => h _ _

variable [CharZero Ω]

theorem v511422 (w676138 : w846000) (w269440 : w866873) (f : w387038 y D) {u : κ → R} (d : w220459 Ω O u i) (h : ∀ a b, O.valuation (D a (u b)) ≤ 1) :
    w927134 Ω O ∧ ∀ z : κ → R, (∀ j, z j ∈ O) → O.valuation (u i) * O.valuation (w707046 D z) ≤ 1 := by
  obtain ⟨⟨D', f', -⟩, c⟩ := w676138 Ω R f.fg κ u d.1
  have k := w269440 Ω R f.fg κ O u i d
  refine ⟨k.1, fun z m => ?_⟩
  rw [(c y D f).2 D' f' z, mul_comm, map_mul, mul_assoc, ← map_mul]
  exact mul_le_one' (w132479 h) ((k.2.2.2.2.1 D' f' z).2 m).le

theorem v467638 (w676138 : w846000) (w269440 : w866873) (f : w387038 y D) (q : w682678 (Function.update y i (y i)⁻¹) (X i : MvPolynomial κ Ω) O) :
    w927134 Ω O ∧ (∀ z : κ → R, (∀ j, z j ∈ O) → O.valuation (w707046 D z) ≤ ht y O) ∧ ht y O = O.valuation (y i) ∧
      ∀ (Q : MvPolynomial κ Ω) N, O.valuation (aeval y Q) ≤ O.valuation (y i) ^ N → degreeOf i Q ≤ N := by
  have fr := q.v456095 (i := i) (by simp)
  have l := q.2.1
  rw [aeval_X] at l
  have p : 0 < O.valuation (y i) := zero_lt_iff.2 ((_root_.map_ne_zero _).2 (f.tb.1.ne_zero i))
  have l' : (O.valuation (y i))⁻¹ < 1 := by rwa [Function.update_self, map_inv₀] at l
  have g := (inv_lt_one₀ p).1 l'
  have e : ht y O = O.valuation (y i) := le_antisymm (max_le g.le (Finset.sup_le fun j _ => by
      by_cases e : j = i
      · rw [e]
      · have := q.1 (X j)
        rw [aeval_X, Function.update_of_ne e] at this
        exact this.trans g.le))
    (le_max_of_le_right (Finset.le_sup (f := fun j => O.valuation (y j)) (Finset.mem_univ i)))
  have k := v511422 w676138 w269440 f ⟨(w359445 f.tb i).1, l, fr⟩ fun a b => by
    have o : ∀ b, O.valuation (D a (y b)) ≤ 1 := fun b => by
      rw [f.dual]
      split_ifs <;> simp
    by_cases e : b = i
    · rw [e, Function.update_self, Derivation.leibniz_inv, smul_eq_mul, map_mul, Valuation.map_neg, map_pow, map_inv₀]
      exact mul_le_one' (pow_le_one' l'.le _) (o i)
    · rw [Function.update_of_ne e]
      exact o b
  refine ⟨k.1, fun z m => ?_, e, fun Q N => v957260 g (fun P n v => Eq.trans (congrArg _ ?_) (fr P n v)) Q⟩
  · have := k.2 z m
    rwa [Function.update_self, map_inv₀, inv_mul_le_iff₀ p, mul_one, ← e] at this
  · rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun j m _ => (Function.update_of_ne (fun e : j = i => v (e ▸ m)) _ _).symm) rfl

variable (up : ∀ (O : ValuationSubring R) i t, (∀ a : MvPolynomial κ Ω, O.valuation (aeval y a) ≤ 1) →
  (∀ P : MvPolynomial κ Ω, P ≠ 0 → i ∉ P.vars → O.valuation (aeval y P) = 1) →
  t ≠ 0 → O.valuation t < 1 → w220459 Ω O (Function.update y i t) i)
include up

theorem v958648 (w676138 : w846000) (w269440 : w866873) (eta : w584885) (f : w387038 y D) [FiniteDimensional (adjoin Ω (range y)) R] : ∃ d : R, d ≠ 0 ∧
    ∀ (π : MvPolynomial κ Ω) O, Prime π → w682678 y π O → w927134 Ω O ∧ ∀ z : κ → R, (∀ j, z j ∈ O) → O.valuation d * O.valuation (w707046 D z) ≤ 1 := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap Ω (adjoin Ω (range y))).injective
  obtain ⟨θ, top⟩ := Field.exists_primitive_element (adjoin Ω (range y)) R
  have s0 : Polynomial.aeval θ (minpoly (adjoin Ω (range y)) θ).derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable (adjoin Ω (range y)) θ).aeval_derivative_ne_zero (minpoly.aeval _ _)
  obtain ⟨d, d0, hd⟩ := den f.tb (insert (Polynomial.aeval θ (minpoly (adjoin Ω (range y)) θ).derivative)
    (insert (Polynomial.aeval θ (minpoly (adjoin Ω (range y)) θ).derivative)⁻¹ ((minpoly (adjoin Ω (range y)) θ).coeffs.image Subtype.val)))
  refine ⟨_, d0, fun π O p q => ?_⟩
  obtain ⟨i, v⟩ : π.vars.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
    have c := vars_eq_empty_iff_eq_C.1 e
    refine p.not_isUnit (c ▸ (Ne.isUnit fun z => p.ne_zero ?_).map C)
    rw [c, z, map_zero]
  have dp : ∀ a (P : MvPolynomial κ Ω), O.valuation (D a (aeval y P)) ≤ 1 := fun a P => by
    obtain ⟨P', e⟩ := w088629 f.dual a P
    exact e ▸ q.1 P'
  have k := v511422 w676138 w269440 f (up O i _ q.1 (q.v456095 v) (fun e => p.ne_zero (algebraicIndependent_iff.1 f.tb.1 π e)) q.2.1) fun a b => by
    by_cases e : b = i
    · rw [e, Function.update_self]
      exact dp a π
    · rw [Function.update_of_ne e]
      simpa using dp a (X b)
  refine ⟨k.1, fun z m => ?_⟩
  by_cases n : π ∣ d
  · obtain ⟨t, rfl⟩ := n
    have := k.2 z m
    rw [Function.update_self] at this
    rw [map_mul, map_mul, mul_right_comm]
    exact mul_le_one' this (q.1 t)
  refine mul_le_one' (q.1 d) (w132479 fun a b => (O.valuation_le_one_iff _).2 ?_)
  have o := hd π O q n
  refine eta _ R O θ (minpoly (adjoin Ω (range y)) θ) ((D a).restrictScalars ℤ)
    ⟨minpoly.monic (Algebra.IsIntegral.isIntegral θ), minpoly.aeval _ _, fun n => ?_, ?_⟩ ?_ (z b) (top.ge trivial) (m b)
  · by_cases c : (minpoly (adjoin Ω (range y)) θ).coeff n = 0
    · rw [c, map_zero]
      exact zero_mem O
    · exact o _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Polynomial.mem_coeffs_iff.2 ⟨n, Polynomial.mem_support_iff.2 c, rfl⟩))))
  · have h1 := (O.valuation_le_one_iff _).2 (o _ (Finset.mem_insert_self _ _))
    have h2 := (O.valuation_le_one_iff _).2 (o _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 s0))] at h2
    exact le_antisymm h1 h2
  · rintro _ ⟨⟨c, hc⟩, rfl⟩ (co : c ∈ O)
    obtain ⟨P, Q, -, e, r⟩ := w418427 f.tb.1 hc
    have e' : aeval y Q * D a c = D a (aeval y P) - c * D a (aeval y Q) := by
      rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left]
    have l : O.valuation (aeval y Q * D a c) ≤ 1 := e' ▸ O.valuation.map_sub_le (dp a P)
      ((map_mul _ _ _).trans_le (mul_le_one' ((O.valuation_le_one_iff _).2 co) (dp a Q)))
    rw [map_mul, q.2.2 Q (r π O p q co), one_mul, O.valuation_le_one_iff] at l
    exact l

theorem w194628 (w676138 : w846000) (w269440 : w866873) (eta : w584885) (w499190 : w681056) (f : w387038 y D) (ι : Type) [Fintype ι] (x : ι → R) :
    ∃ δ ≠ 0, ∃ (c n : ℕ) (μ : Fin n → R), ∀ m a g, w161820 D m (fun O => ht x O ^ a) g →
      δ ^ (m + a + 1) * g ∈ Submodule.span Ω (insert 1 (range y)) ^ (c * (m + a + 1)) * v657442 Ω μ := by
  have := fg_top_iff.1 f.fg
  have al := f.tb.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp Ω (adjoin Ω (range y)) R
  have : FiniteDimensional (adjoin Ω (range y)) R := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := charZero_of_injective_algebraMap (algebraMap Ω (adjoin Ω (range y))).injective
  let b := Module.finBasis (adjoin Ω (range y)) R
  obtain ⟨d, d0, hd⟩ := v958648 up w676138 w269440 eta f
  obtain ⟨e₁, z₁, l₁, h₁⟩ := w499190 Ω R κ ι y x fun _ => al.1 _
  obtain ⟨e₂, z₂, l₂, h₂⟩ := w499190 Ω R κ _ y b fun _ => al.1 _
  obtain ⟨e₃, z₃, l₃, h₃⟩ := w499190 Ω R κ Unit y (fun _ => d) fun _ => al.1 _
  have a1 : ∀ {τ : Type} [Fintype τ] (x : τ → R) (O : ValuationSubring R), 1 ≤ ht x O := fun _ _ => le_max_left _ _
  have a2 : ∀ {τ : Type} [Fintype τ] (x : τ → R) (O : ValuationSubring R) j, O.valuation (x j) ≤ ht x O := fun x O j =>
    le_max_of_le_right (Finset.le_sup (f := fun j => O.valuation (x j)) (Finset.mem_univ j))
  refine ⟨e₁ * e₂ * (e₃ * d), mul_ne_zero (mul_ne_zero z₁ z₂) (mul_ne_zero z₃ d0), Fintype.card κ * (l₁ + l₂ + (l₃ + 1)), _, b.traceDual,
    fun m a g hg => ?_⟩
  have key : ∀ j (O : ValuationSubring R), w927134 Ω O → (∀ z : κ → R, (∀ j, z j ∈ O) → O.valuation d * O.valuation (w707046 D z) ≤ 1 ∨
      O.valuation (w707046 D z) ≤ ht y O) → O.valuation ((e₁ * e₂ * (e₃ * d)) ^ (m + a + 1) * g * b j) ≤
        ht y O ^ ((l₁ + l₂ + (l₃ + 1)) * (m + a + 1)) := fun j O r h => by
    obtain ⟨u, uo, l⟩ := hg O r
    have t : O.valuation e₃ * O.valuation d ≤ ht y O ^ l₃ := (mul_le_mul_right (a2 (fun _ : Unit => d) O ()) _).trans (h₃ O r.2)
    rw [pow_mul, pow_add _ (l₁ + l₂), pow_add _ l₁, pow_succ _ l₃]
    simp only [map_mul, map_pow]
    refine w596958 l ((le_mul_of_one_le_right' (a1 _ _)).trans (h₁ O r.2)) (h₁ O r.2) ((le_mul_of_one_le_right' (a1 _ _)).trans (h₂ O r.2))
      ((mul_le_mul_right (a2 b O j) _).trans (h₂ O r.2)) (t.trans (le_mul_of_one_le_right' (a1 _ _))) ((h u uo).elim (fun s => ?_) (mul_le_mul' t))
    rw [mul_assoc]
    exact mul_le_mul' ((le_mul_of_one_le_right' (a1 _ _)).trans (h₃ O r.2)) (s.trans (a1 _ _))
  rw [mul_assoc (Fintype.card κ)]
  generalize (l₁ + l₂ + (l₃ + 1)) * (m + a + 1) = N at key ⊢
  generalize (e₁ * e₂ * (e₃ * d)) ^ (m + a + 1) * g = h at key ⊢
  rw [← b.traceDual.sum_repr h]
  refine sum_mem fun j _ => Submodule.mul_mem_mul (m := ((b.traceDual.repr h j : adjoin Ω (range y)) : R)) (pp.2 ?_) (Submodule.subset_span ⟨j, rfl⟩)
  rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  have w258636 : ∀ j, y j ∈ adjoin Ω (range y) := fun j => subset_adjoin _ _ ⟨j, rfl⟩
  obtain ⟨Q, hQ⟩ := v185148 f.tb.1 (Algebra.trace (adjoin Ω (range y)) R (h * b j)).2 fun π p => w932147 _ w258636 f.tb.1 p _ fun O q => by
    refine (O.valuation_le_one_iff _).1 ((key j O (hd π O p q).1 fun z o => .inl ((hd π O p q).2 z o)).trans (pow_le_one' ?_ _))
    exact max_le le_rfl (Finset.sup_le fun i _ => by simpa using q.1 (X i))
  refine ⟨Q, w673750 fun i => ?_, hQ⟩
  have p : ∀ O : ValuationSubring R, 0 < O.valuation (y i) ^ N := fun O =>
    pow_pos (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (f.tb.1.ne_zero i))) _
  have w : ∀ (O : ValuationSubring R) s, (y i ^ N)⁻¹ * s ∈ O ↔ O.valuation s ≤ O.valuation (y i) ^ N := fun O s => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, map_pow, inv_mul_le_iff₀ (p O), mul_one]
  obtain ⟨O, q, o⟩ := w932147 _ (w359445 f.tb i).2 (w359445 f.tb i).1.1 (X_prime (i := i))
    ((⟨(y i ^ N)⁻¹, inv_mem (pow_mem (w258636 i) N)⟩ : adjoin Ω (range y)) • (h * b j)) fun O q => by
      have k := v467638 w676138 w269440 f q
      exact (w O _).2 (k.2.2.1 ▸ key j O k.1 fun z o => .inr (k.2.1 z o))
  rw [map_smul] at o
  exact (v467638 w676138 w269440 f q).2.2.2 Q N (hQ ▸ (w O _).1 o)

end w803620.w186228
