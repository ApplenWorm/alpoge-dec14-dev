import P.M72690
set_option autoImplicit false

noncomputable section
namespace w258468.w699707.C
open Polynomial WithZero

section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ) {t : Γ}
def w902116 (t : Γ) (p : K[X]) : Γ := p.support.sup fun a => V (p.coeff a) * t ^ a
theorem w301545 (p : K[X]) (a : ℕ) : V (p.coeff a) * t ^ a ≤ w902116 V t p := by
  by_cases h : a ∈ p.support
  · exact Finset.le_sup (f := fun a => V (p.coeff a) * t ^ a) h
  · rw [notMem_support_iff.1 h, map_zero, zero_mul]
    exact zero_le
theorem w014922 {p : K[X]} {γ : Γ} (h : ∀ a, V (p.coeff a) * t ^ a ≤ γ) : w902116 V t p ≤ γ := Finset.sup_le fun a _ => h a
theorem w045868 (c : K) (a : ℕ) : w902116 V t (monomial a c) = V c * t ^ a := by
  refine (w014922 V fun b => ?_).antisymm (by simpa using w301545 V (t := t) (monomial a c) a)
  rw [coeff_monomial]
  split_ifs with h
  · rw [h]
  · simp
theorem w853551 : w902116 V t 0 = 0 := by simpa using w045868 V (t := t) 0 0
theorem top (t0 : 0 < t) {p : K[X]} (h : p ≠ 0) : ∃ i, V (p.coeff i) * t ^ i = w902116 V t p ∧ 0 < w902116 V t p ∧ ∀ a > i, V (p.coeff a) * t ^ a < w902116 V t p := by
  classical
  have p0 : 0 < w902116 V t p := (mul_pos ((V.pos_iff).2 (leadingCoeff_ne_zero.2 h)) (pow_pos t0 _)).trans_le (w301545 V p p.natDegree)
  obtain ⟨i, m, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h) fun a => V (p.coeff a) * t ^ a
  obtain ⟨j, n, l⟩ := (p.support.filter fun a => V (p.coeff a) * t ^ a = w902116 V t p).exists_max_image id ⟨i, Finset.mem_filter.2 ⟨m, e.symm⟩⟩
  refine ⟨j, (Finset.mem_filter.1 n).2, p0, fun a b => (w301545 V p a).lt_of_ne fun q => b.not_ge (l a (Finset.mem_filter.2 ⟨mem_support_iff.2 fun z => p0.ne ?_, q⟩))⟩
  rw [← q, z, map_zero, zero_mul]
theorem term (p q : K[X]) {n : ℕ} {x : ℕ × ℕ} (h : x.1 + x.2 = n) :
    V (p.coeff x.1 * q.coeff x.2) * t ^ n = V (p.coeff x.1) * t ^ x.1 * (V (q.coeff x.2) * t ^ x.2) := by
  rw [← h, map_mul, pow_add, mul_mul_mul_comm]
def w991681 (t0 : 0 < t) : Valuation K[X] Γ where
  toFun := w902116 V t
  map_zero' := w853551 V
  map_one' := by simpa using w045868 V (t := t) 1 0
  map_mul' p q := by
    refine (w014922 V fun n => ?_).antisymm ?_
    · rw [coeff_mul, ← le_div_iff₀ (pow_pos t0 n)]
      exact V.map_sum_le fun x h => (le_div_iff₀ (pow_pos t0 n)).2 ((term V p q (Finset.HasAntidiagonal.mem_antidiagonal.1 h)).trans_le (mul_le_mul' (w301545 V p _) (w301545 V q _)))
    by_cases a : p = 0
    · simp [a, w853551]
    by_cases b : q = 0
    · simp [b, w853551]
    obtain ⟨i, w674330, w399631, w514551⟩ := top V t0 a
    obtain ⟨j, w630743, w367541, w030712⟩ := top V t0 b
    have m : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    have e := term V (t := t) p q (x := (i, j)) rfl
    rw [w674330, w630743] at e
    refine le_of_eq_of_le ?_ (w301545 V (p * q) (i + j))
    rw [coeff_mul, ← Finset.add_sum_erase _ _ m, V.map_add_eq_of_lt_left, e]
    refine V.map_sum_lt (left_ne_zero_of_mul (e.trans_ne (mul_pos w399631 w367541).ne')) fun x h => lt_of_mul_lt_mul_right (a := t ^ (i + j)) ?_ zero_le
    obtain ⟨n, h⟩ := Finset.mem_erase.1 h
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    rw [e, term V p q this]
    rcases lt_or_ge i x.1 with l | l
    · exact (mul_le_mul_right (w301545 V q _) _).trans_lt (mul_lt_mul_of_pos_right (w514551 _ l) w367541)
    · exact (mul_le_mul_left (w301545 V p _) _).trans_lt (mul_lt_mul_of_pos_left (w030712 _ (by_contra fun c => n (Prod.ext (by omega) (by omega)))) w399631)
  map_add_le_max' p q := w014922 V fun a => by
    rw [coeff_add]
    rcases V.map_add' (p.coeff a) (q.coeff a) with h | h
    · exact ((mul_le_mul_left h _).trans (w301545 V p a)).trans (le_max_left _ _)
    · exact ((mul_le_mul_left h _).trans (w301545 V q a)).trans (le_max_right _ _)
end

variable {k K M : Type} [Field k] [Field K] [Field M] [Algebra K M] [Algebra k M] {y : M}
def w413139 (K : Type) [Field K] [Algebra K M] (y : M) (W : Valuation M ℤᵐ⁰) : Prop := ∀ (p : K[X]) a, W (algebraMap K M (p.coeff a) * y ^ a) ≤ W (aeval y p)
theorem w348245 (tr : Transcendental K y) (g : IntermediateField.adjoin K {y} = ⊤) :
    ∃ _ : Algebra K[X] M, IsFractionRing K[X] M ∧ ∀ p : K[X], algebraMap K[X] M p = aeval y p := by
  let := (aeval (R := K) y).toRingHom.toAlgebra
  have : FaithfulSMul K[X] M := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 tr)
  exact ⟨_, .of_field _ _ fun a => (IntermediateField.mem_adjoin_simple_iff K a).1 (g.ge IntermediateField.mem_top), fun _ => rfl⟩
theorem w290733 (tr : Transcendental K y) (g : IntermediateField.adjoin K {y} = ⊤) (V : Valuation K ℤᵐ⁰) (τ : ℤ) :
    ∃ W : Valuation M ℤᵐ⁰, (∀ c (a : ℕ), W (algebraMap K M c * y ^ a) = V c * exp τ ^ a) ∧ w413139 K y W := by
  obtain ⟨_, _, e⟩ := w348245 tr g
  have t0 : (0 : ℤᵐ⁰) < exp τ := exp_pos
  have s : nonZeroDivisors K[X] ≤ (w991681 V t0).supp.primeCompl := fun p h z => (top V t0 (nonZeroDivisors.ne_zero h)).elim fun _ a => a.2.1.ne' z
  have w : ∀ p, (w991681 V t0).extendToLocalization s M (aeval y p) = w902116 V (exp τ) p := fun p => by
    rw [← e, Valuation.extendToLocalization_apply_map_apply]
    rfl
  have m : ∀ c (a : ℕ), (w991681 V t0).extendToLocalization s M (algebraMap K M c * y ^ a) = V c * exp τ ^ a := fun c a => by rw [← aeval_monomial, w, w045868]
  exact ⟨_, m, fun p a => by rw [m, w]; exact w301545 V p a⟩
theorem v185148 (tr : Transcendental K y) (g : IntermediateField.adjoin K {y} = ⊤) {f : M} (h : ∀ W : Valuation M ℤᵐ⁰, (∃ ϖ, W ϖ = exp (-1)) → (∀ p : K[X], W (aeval y p) ≤ 1) →
    (∀ x, W x ≤ 1 → ∃ p q : K[X], W (aeval y q) = 1 ∧ x * aeval y q = aeval y p) → W f ≤ 1) : ∃ p : K[X], aeval y p = f := by
  obtain ⟨_, _, e⟩ := w348245 tr g
  obtain ⟨p, hp⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := K[X]) M f fun v =>
    h _ (v.valuation_exists_uniformizer M) (fun p => e p ▸ v.valuation_le_one p) fun x l => by
      obtain ⟨p, q, a⟩ := v.exists_primeCompl_mul_eq_of_integer x l
      exact ⟨p, q, e q ▸ (v.valuation_eq_one_iff_notMem (K := M)).2 q.2, by rwa [e, e] at a⟩
  exact ⟨p, (e p).symm.trans hp⟩

theorem w630540 (W : Valuation M ℤᵐ⁰) {ϖ : M} (h : W ϖ = exp (-1)) : IsDiscreteValuationRing W.valuationSubring := by
  have : W.IsNontrivial := ⟨ϖ, by simp [h], by simp [h]⟩
  infer_instance
theorem w891295 {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  rcases eq_or_ne a 0 with rfl | n
  · exact zero_le
  · rw [← exp_log n, ← exp_zero, exp_lt_exp] at h
    rw [← exp_log n, exp_le_exp]
    omega
theorem w465570 (P : ValuationSubring K) [IsDiscreteValuationRing P] : ∃ v : Valuation K ℤᵐ⁰, v.IsEquiv P.valuation ∧ ∃ ϖ, v ϖ = exp (-1) :=
  ⟨(IsDiscreteValuationRing.maximalIdeal P).valuation K, Valuation.isEquiv_of_val_le_one fun x => by
    rw [P.valuation_le_one_iff]
    exact ⟨fun h => (IsDiscreteValuationRing.exists_lift_of_le_one h).elim fun a e => e ▸ a.2, fun h => (IsDiscreteValuationRing.maximalIdeal P).valuation_le_one (⟨x, h⟩ : P)⟩,
    (IsDiscreteValuationRing.maximalIdeal P).valuation_exists_uniformizer K⟩

variable {W : Valuation M ℤᵐ⁰} (δ : Derivation k M M) (g : IntermediateField.adjoin K {y} = ⊤) (G : w413139 K y W)
theorem v777704 (g : IntermediateField.adjoin K {y} = ⊤) {Q : M → Prop} (h : ∀ p : K[X], aeval y p ≠ 0 → Q (aeval y p)) (d : ∀ a b, a ≠ 0 → b ≠ 0 → Q a → Q b → Q (a / b)) (f : M)
    (n : f ≠ 0) : Q f := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K f).1 (g.ge IntermediateField.mem_top)
  obtain ⟨a, b⟩ := div_ne_zero_iff.1 n
  exact d _ _ a b (h p a) (h q b)
theorem v341924 {a b : M} (a0 : a ≠ 0) (w277002 : b ≠ 0) : δ (a / b) / (a / b) = δ a / a - δ b / b := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem v751435 (p : K[X]) : aeval y p = ∑ a ∈ p.support, algebraMap K M (p.coeff a) * y ^ a := by rw [aeval_def, eval₂_eq_sum, Polynomial.sum]
include g G
theorem v925712 (h : ∀ c (a : ℕ), W (δ (algebraMap K M c * y ^ a)) ≤ W (algebraMap K M c * y ^ a)) (f : M) : W (δ f) ≤ W f := by
  by_cases n : f = 0
  · simp [n]
  have := v777704 g (Q := fun f => W (δ f / f) ≤ 1) (fun p n => by
    rw [map_div₀, div_le_one₀ ((W.pos_iff).2 n), congrArg δ (v751435 p), map_sum]
    exact W.map_sum_le fun a _ => (h _ a).trans (G p a)) (fun a b a0 w277002 p q => by rw [v341924 δ a0 w277002]; exact W.map_sub_le p q) f n
  rwa [map_div₀, div_le_one₀ ((W.pos_iff).2 n)] at this
theorem strict (h : ∀ c (a : ℕ) m, m = algebraMap K M c * y ^ a → m ≠ 0 → W (δ m / m + (log (W m) : ℤ)) < 1) (f : M) (l : W f ≤ 1) : W (δ f) < 1 := by
  have w662402 : ∀ z : ℤ, W (z : M) ≤ 1 := fun z => intCast_mem W.valuationSubring z
  by_cases n : f = 0
  · simp [n]
  have := v777704 g (Q := fun f => W (δ f / f + (log (W f) : ℤ)) < 1) (fun p n => by
    generalize e : log (W (aeval y p)) = z
    rw [div_add' _ _ _ n, map_div₀, div_lt_one₀ ((W.pos_iff).2 n), congrArg δ (v751435 p), congrArg ((z : M) * ·) (v751435 p), map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine W.map_sum_lt ((W.ne_zero_iff).2 n) fun a _ => ?_
    have b := G p a
    have c := h (p.coeff a) a _ rfl
    generalize algebraMap K M (p.coeff a) * y ^ a = m at b c
    by_cases m0 : m = 0
    · simpa [m0] using (W.pos_iff).2 n
    rw [show δ m + z * m = (δ m / m + (log (W m) : ℤ)) * m + ((z - log (W m) : ℤ) : M) * m by push_cast; field_simp; ring]
    refine W.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_lt_of_lt_one_left ((W.pos_iff).2 m0) (c m0)).trans_le b
    · rcases b.eq_or_lt with b | b
      · simpa [b, e] using (W.pos_iff).2 n
      · exact (mul_le_of_le_one_left' (w662402 _)).trans_lt b) (fun a b a0 w277002 p q => by
    rw [v341924 δ a0 w277002, map_div₀ W a, log_div ((W.ne_zero_iff).2 a0) ((W.ne_zero_iff).2 w277002), Int.cast_sub, sub_add_sub_comm]
    exact W.map_sub_lt p q) f n
  rw [show δ f = (δ f / f + (log (W f) : ℤ)) * f - (log (W f) : ℤ) * f by field_simp; ring]
  refine W.map_sub_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' l).trans_lt this
  · rcases l.eq_or_lt with b | b
    · simp [b]
    · exact (mul_le_of_le_one_left' (w662402 _)).trans_lt b
omit g G
theorem w838509 {σ : Type} [Fintype σ] [DecidableEq σ] (T : Matrix (Option σ) (Option σ) M) (h : ∀ b, T none (some b) = 0) :
    T.det = T none none * (T.submatrix some some).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} σ).symm, ← Matrix.fromBlocks_toBlocks (T.submatrix _ _),
    show (T.submatrix (Equiv.optionEquivSumPUnit.{0} σ).symm (Equiv.optionEquivSumPUnit.{0} σ).symm).toBlocks₂₁ = 0 from Matrix.ext fun _ b => h b, Matrix.det_fromBlocks_zero₂₁, mul_comm, Matrix.det_unique]
  rfl
theorem v952775 (μ a : ℕ) (h : 0 < μ) (x : ℤ) : ((a ⌈/⌉ μ : ℕ) : ℤ) ≤ x ↔ (a : ℤ) ≤ μ * x := by
  rcases lt_or_ge x 0 with l | l
  · exact iff_of_false (by omega) (by nlinarith)
  · lift x to ℕ using l
    exact_mod_cast ceilDiv_le_iff_le_mul h

open w803620 w740347.w196953.J
theorem v454453 {c : M} (s : M) (a : ℕ) (h : δ y = s * y) : δ (c * y ^ a) = (δ c + a * s * c) * y ^ a := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, h]
  cases a <;> simp <;> ring
variable {σ : Type} [Fintype σ] [DecidableEq σ]
def w534867 (E : σ → Derivation k M M) (Θ : M) (O : ValuationSubring M) : Prop := w927134 k O ∧ ∀ g, w588642 E O 1 g 1 → O.valuation g ≤ O.valuation Θ
theorem w571971 {E : σ → Derivation k M M} {ϖ s : M} (h : W ϖ = exp (-1)) (o : ∀ c, W (algebraMap k M c) ≤ 1) (T : Matrix σ σ M)
    (w374330 : ∀ r x, W x ≤ 1 → W (∑ a, T r a * E a x) ≤ 1) (s0 : s ≠ 0) (l : W s ≤ W T.det) : w534867 E s⁻¹ W.valuationSubring := by
  refine ⟨⟨w630540 W h, o⟩, fun g ⟨u, m, b⟩ => (W.isEquiv_valuation_valuationSubring _ _).1 ?_⟩
  rw [one_mul, pow_one, ← W.isEquiv_valuation_valuationSubring] at b
  have : T.det * w707046 E u ∈ W.valuationSubring := by
    rw [w707046, ← Matrix.det_mul, Matrix.det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => w374330 _ _ (m i))
  rw [map_inv₀, ← one_div, le_div_iff₀ ((W.pos_iff).2 s0), mul_comm]
  exact (mul_le_mul' l b).trans ((map_mul W _ _).ge.trans this)

variable [CharZero k] [Algebra k K] [IsScalarTower k K M] {z : σ → K} {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (w001209 : w387038 z D)
  (w864189 : w387038 (Option.elim · y (algebraMap K M ∘ z)) E)
include w001209 w864189
theorem w568829 (r : Option σ) (c : K) : E r (algebraMap K M c) = algebraMap K M (r.elim 0 fun a => D a c) := by
  have := w001209.v709014
  have e := v113546 w001209.dual (IsScalarTower.toAlgHom k K M) (E r) c
  have d : ∀ b, E r (algebraMap K M (z b)) = if r = some b then 1 else 0 := fun b => w864189.dual r (some b)
  cases r <;> simpa [d] using e
theorem f670928 (r : Option σ) (p : K[X]) : ∃ q : K[X], E r (aeval y p) = aeval y q ∧ (r = none → q = derivative p) := by
  have d : E r y = if r = none then 1 else 0 := w864189.dual r none
  induction p using Polynomial.induction_on' with
  | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', by simp [a.1, b.1], fun h => by simp [a.2 h, b.2 h]⟩
  | monomial n c =>
    rw [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, w568829 w001209 w864189, d]
    cases r with
    | none => exact ⟨_, by simp [derivative_monomial, mul_assoc], fun _ => rfl⟩
    | some a => exact ⟨monomial n (D a c), by simp [mul_comm], nofun⟩
theorem v159054 : Transcendental K y := fun h => by
  have := w684624 k K
  obtain ⟨q, a, b⟩ := f670928 w001209 w864189 none (minpoly K y)
  rw [minpoly.aeval, map_zero, b rfl] at a
  exact (minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K y) a.symm
theorem w253539 : y ≠ 0 := fun h => v159054 w001209 w864189 (h ▸ isAlgebraic_zero)
include g
theorem fin {f : M} (h : ∀ O, w534867 E (y ^ 2)⁻¹ O → (∀ p : K[X], aeval y p ∈ O) → f ∈ O) : ∃ p : K[X], aeval y p = f :=
  v185148 (v159054 w001209 w864189) g fun W ⟨ϖ, a⟩ b c => h _ (w571971 a (fun s => by simpa [← IsScalarTower.algebraMap_apply] using b (C (algebraMap k K s))) 1 (fun r x l => by
    obtain ⟨p, q, u, e⟩ := c x l
    obtain ⟨p', a, -⟩ := f670928 w001209 w864189 r p
    obtain ⟨q', d, -⟩ := f670928 w001209 w864189 r q
    rw [← e, Derivation.leibniz, d, smul_eq_mul, smul_eq_mul, ← eq_sub_iff_add_eq'] at a
    have := W.map_sub_le (b p') ((map_mul W x _).trans_le (mul_le_one' l (b q')))
    rw [← a, map_mul, u, one_mul] at this
    simpa [Matrix.one_apply] using this) (pow_ne_zero 2 (w253539 w001209 w864189)) (by rw [Matrix.det_one, map_one, map_pow]; exact pow_le_one' ((congrArg W (aeval_X y)).ge.trans (b X)) 2)) b
theorem v467638 : ∃ W : Valuation M ℤᵐ⁰, w534867 E (y ^ 2)⁻¹ W.valuationSubring ∧ w413139 K y W ∧ ∀ c ≠ 0, ∀ a : ℕ, W (algebraMap K M c * y ^ a) = exp (a : ℤ) := by
  classical
  obtain ⟨W, w, G⟩ := w290733 (v159054 w001209 w864189) g 1 1
  have w247127 : ∀ c ≠ 0, ∀ a : ℕ, W (algebraMap K M c * y ^ a) = exp (a : ℤ) := fun c n a => by rw [w, Valuation.one_apply_of_ne_zero n, one_mul, ← exp_nsmul, nsmul_one]
  have w961203 : W y = exp 1 := by simpa using w247127 1 one_ne_zero 1
  refine ⟨W, w571971 (ϖ := y⁻¹) (by rw [map_inv₀, w961203, exp_neg]) (fun c => ?_) (Matrix.diagonal (Option.elim · (y ^ 2) fun _ => 1)) (fun r x l => ?_)
    (pow_ne_zero 2 (w253539 w001209 w864189)) (by simp), G, w247127⟩
  · simpa [← IsScalarTower.algebraMap_apply] using (w (algebraMap k K c) 0).trans_le (by simpa using Valuation.one_apply_le_one _)
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases r with
  | none =>
    have := w891295 (strict (-y • E none) g G (fun c a m e n => by
      have c0 : c ≠ 0 := fun h => n (by simp [e, h])
      rw [e, w247127 c c0, v454453 _ (-1) a (by simp [show E none y = 1 from w864189.dual none none]), Derivation.smul_apply, w568829 w001209 w864189, ← e]
      simp [mul_assoc, ← e, neg_div, n]) x l)
    rw [show Option.elim (none : Option σ) (y ^ 2) (fun _ => 1) * E none x = -(y * (-y • E none) x) by simp; ring, Valuation.map_neg, map_mul, w961203]
    exact (mul_le_mul_right this _).trans_eq (by rw [← exp_add]; rfl)
  | some b =>
    refine le_of_eq_of_le (congrArg W (one_mul _)) ((v925712 _ g G (fun c a => ?_) x).trans l)
    rw [v454453 _ 0 a (by simp [show E (some b) y = 0 from w864189.dual (some b) none]), w568829 w001209 w864189, mul_zero, zero_mul, add_zero, w, w]
    by_cases n : c = 0
    · simp [n]
    · exact mul_le_mul_left (by rw [Valuation.one_apply_of_ne_zero n]; exact Valuation.one_apply_le_one _) _

theorem v439092 (w676138 : w846000) (w102785 : w866873) {P : ValuationSubring K} {u : σ → K} {i : σ} (w269440 : w220459 k P u i) (un : w369767 P (u i)) (μ : ℕ) :
    ∃ W : Valuation M ℤᵐ⁰, w534867 E (y ^ 2)⁻¹ W.valuationSubring ∧ w413139 K y W ∧ ∀ c (a : ℕ) π, w369767 P π →
      (P.valuation (c * π ^ (a - a ⌈/⌉ μ)) ≤ P.valuation (w707046 D u ^ a) ↔ W (algebraMap K M c * y ^ a) ≤ 1) := by
  classical
  have := w001209.v709014
  have := w684624 k M
  obtain ⟨⟨D', w338389, -⟩, h⟩ := w676138 k K w001209.fg σ u w269440.1
  obtain ⟨w847787, h⟩ := h z D w001209
  have w585370 : w707046 D u * w707046 D' z = 1 := by
    rw [← h D' w338389, w707046, ← Matrix.det_one (n := σ)]
    exact congrArg _ (Matrix.ext fun a b => (w001209.dual a b).trans Matrix.one_apply.symm)
  obtain ⟨⟨d1, d2⟩, d3, -, -, w485701, -⟩ := w102785 k K w001209.fg σ P u i w269440
  obtain ⟨v, q, ϖ, w232936⟩ := w465570 P
  have w654060 : ∀ π, w369767 P π → v π = exp (-1) := fun π a => (w891295 (q.lt_one_iff_lt_one.2 a.2.1)).antisymm
    (w232936 ▸ (q _ _).2 (a.2.2 ϖ (q.lt_one_iff_lt_one.1 (by rw [w232936, ← exp_zero, exp_lt_exp]; omega))))
  obtain ⟨ρ, w108872, w971198, w553964⟩ : ∃ ρ : σ → K, ρ i = u i ∧ ∏ b, ρ b = u i ∧ ∀ b c, v (ρ b * D' b c) ≤ v c := by
    refine ⟨Function.update 1 i (u i), Function.update_self .., by simp [Finset.prod_update_of_mem], fun b c => (q _ _).2 ?_⟩
    have := (w485701 D' w338389 (Function.update u b c)).1
    rw [w069090.w215508 w338389.dual, ← map_prod, Finset.prod_update_of_mem (Finset.mem_univ b), map_mul _ c, map_prod] at this
    have le : ∀ j, P.valuation (u j) ≤ 1 := fun j => (P.valuation_le_one_iff _).2 (d3 j)
    by_cases e : b = i
    · rw [e, Function.update_self, mul_comm]
      exact e ▸ this.trans (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => le j))
    · rw [Function.update_of_ne e, Pi.one_apply, one_mul]
      rw [map_mul, ← Finset.mul_prod_erase _ _ (show i ∈ Finset.univ \ {b} by simp [Ne.symm e])] at this
      exact le_of_mul_le_mul_right (this.trans (mul_le_mul_right (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => le j)) _)) ((P.valuation.pos_iff).2 un.1)
  have st : ∀ c ≠ 0, v (u i * D' i c / c + (log (v c) : ℤ)) < 1 := fun c n => by
    generalize e : log (v c) = m
    have p0 := zpow_ne_zero m un.1
    have v1 : v (c * u i ^ m) = 1 := by
      rw [map_mul, map_zpow₀, w654060 _ un, ← exp_log ((v.ne_zero_iff).2 n), e, ← exp_zsmul, ← exp_add]
      simp
    have := (w485701 D' w338389 (Function.update u i (c * u i ^ m))).2 ((Function.forall_update_iff u fun _ a => a ∈ P).2
      ⟨(P.valuation_le_one_iff _).1 (q.eq_one_iff_eq_one.1 v1).le, fun j _ => d3 j⟩)
    rw [w069090.w215508 w338389.dual, ← q.lt_one_iff_lt_one, show D' i (c * u i ^ m) * u i = (u i * D' i c / c + m) * (c * u i ^ m) by
      rw [Derivation.leibniz, Derivation.leibniz_zpow, w338389.dual, zpow_sub_one₀ un.1]
      have := un.1
      simp
      field_simp
      ring, map_mul, v1, mul_one] at this
    exact this
  obtain ⟨α, β, α0, w085426⟩ : ∃ α β : ℕ, α ≠ 0 ∧ (μ = 0 ∧ α = 1 ∧ β = 0 ∨ α = μ ∧ β = 1) := μ.eq_zero_or_pos.elim (fun h => ⟨1, 0, one_ne_zero, .inl ⟨h, rfl, rfl⟩⟩)
    fun h => ⟨μ, 1, h.ne', .inr ⟨rfl, rfl⟩⟩
  obtain ⟨j, vj⟩ : ∃ j, v (w707046 D u) = exp j := ⟨_, (exp_log ((v.ne_zero_iff).2 w847787)).symm⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤ, τ = β - α * (j + 1) := ⟨_, rfl⟩
  obtain ⟨W, w, G⟩ := w290733 (v159054 w001209 w864189) g (v.map (powMonoidWithZeroHom α0) fun _ _ h => pow_le_pow_left' h α) τ
  replace w : ∀ c (a : ℕ), W (algebraMap K M c * y ^ a) = v c ^ α * exp τ ^ a := w
  have w247127 : ∀ c m (a : ℕ), v c = exp m → W (algebraMap K M c * y ^ a) = exp (α * m + a * τ) := fun c m a e => by
    rw [w, e, ← exp_nsmul, ← exp_nsmul, ← exp_add, nsmul_eq_mul, nsmul_eq_mul]
  have w579066 : ∀ c, W (algebraMap K M c) = v c ^ α := fun c => by simpa using w c 0
  have ok : ∀ c, W (algebraMap k M c) ≤ 1 := fun c => by
    rw [IsScalarTower.algebraMap_apply k K M, w579066]
    exact pow_le_one' (q.le_one_iff_le_one.2 ((P.valuation_le_one_iff _).2 (d2 c))) α
  have w662402 : ∀ z : ℤ, W (z : M) ≤ 1 := fun z => intCast_mem W.valuationSubring z
  obtain ⟨Y, hY⟩ : ∃ Y, Y = algebraMap K M (w707046 D u / u i) * y ^ 1 := ⟨_, rfl⟩
  have w448475 : W Y = exp (β : ℤ) := by
    rw [hY, w247127 _ (j + 1) 1 (by rw [map_div₀, vj, w654060 _ un, ← exp_sub, sub_neg_eq_add]), hτ]
    congr 1
    push_cast
    ring
  obtain ⟨δ, hδ⟩ : ∃ δ : σ → Derivation k M M, ∀ b x, δ b x = ∑ a, algebraMap K M (ρ b * D' b (z a)) * E (some a) x :=
    ⟨fun b => ∑ a, algebraMap K M (ρ b * D' b (z a)) • E (some a), fun b x =>
      (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := M) (M := M)) _ _) x).trans (Finset.sum_apply _ _ _)⟩
  have e0 : E none y = 1 := w864189.dual none none
  have w567727 : ∀ b, δ b y = 0 := fun b => by simp [hδ, show ∀ a, E (some a) y = 0 from fun a => w864189.dual (some a) none]
  have w571899 : ∀ b c, δ b (algebraMap K M c) = algebraMap K M (ρ b * D' b c) := fun b c => by
    rw [hδ, show D' b c = _ from v113546 w001209.dual (AlgHom.id k K) (D' b) c, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [w568829 w001209 w864189, ← map_mul, mul_assoc]; rfl
  have w450000 := v925712 (y • E none) g G fun c a => by
    rw [v454453 _ 1 a (by simp [e0]), Derivation.smul_apply, w568829 w001209 w864189, Option.elim, map_zero, smul_zero, zero_add, mul_one, mul_assoc, map_mul]
    exact mul_le_of_le_one_left' (natCast_mem W.valuationSubring a)
  have w456038 := fun b => v925712 (δ b) g G fun c a => by
    rw [v454453 _ 0 a (by simp [w567727]), w571899, mul_zero, zero_mul, add_zero, w, w]
    exact mul_le_mul_left (pow_le_pow_left' (w553964 b c) α) _
  have w475049 := strict ((α : M) • δ i - (τ : M) • y • E none) g G fun c a m e n => by
    have c0 : c ≠ 0 := fun h => n (by simp [e, h])
    have c1 := (map_ne_zero (algebraMap K M)).2 c0
    have w223984 := pow_ne_zero a (w253539 w001209 w864189)
    rw [e, w247127 c _ a (exp_log ((v.ne_zero_iff).2 c0)).symm, log_exp, v454453 _ (-τ : M) a (by simp [e0, w567727]), show _ + _ = α * algebraMap K M (u i * D' i c / c + (log (v c) : ℤ)) by
      simp [w571899, w568829 w001209 w864189, w108872]
      field_simp
      ring, map_mul, w579066]
    exact (mul_le_of_le_one_left' (natCast_mem W.valuationSubring α)).trans_lt (pow_lt_one' (st c c0) α0)
  obtain ⟨ω, w432034⟩ : ∃ ω, W ω = exp (-1) := w085426.elim (fun h => ⟨algebraMap K M (u i), by rw [w579066, w654060 _ un, h.2.1, pow_one]⟩) fun h => ⟨Y⁻¹, by rw [map_inv₀, w448475, h.2, exp_neg]; rfl⟩
  refine ⟨W, w571971 w432034 ok (Matrix.of fun r s => r.elim (s.elim y 0) fun b => s.elim (if b = i then -(Y * τ * y) else 0) fun a =>
    (if b = i then Y * α else 1) * algebraMap K M (ρ b * D' b (z a))) (fun r x l => ?_) (pow_ne_zero 2 (w253539 w001209 w864189)) ?_, G, fun c a π p => ?_⟩
  · rw [Fintype.sum_option]
    cases r with
    | none => simpa using (w450000 x).trans l
    | some b =>
      simp only [Matrix.of_apply, Option.elim, mul_assoc, ← Finset.mul_sum, ← hδ]
      split_ifs with e
      · rw [e, show _ + _ = Y * ((α : M) • δ i - (τ : M) • y • E none) x by simp; ring, map_mul, w448475]
        rcases w085426 with h | h
        · simpa [h.2.2] using (w475049 x l).le
        · exact (mul_le_mul_right (w891295 (w475049 x l)) _).trans_eq (by rw [h.2, ← exp_add]; rfl)
      · simpa using (w456038 b x).trans l
  · rw [w838509 _ fun _ => rfl, show Matrix.submatrix _ some some = Matrix.of fun b a => ((if b = i then Y * α else 1) * algebraMap K M (ρ b)) *
      (algebraMap K M).mapMatrix (Matrix.of fun b a => D' b (z a)) b a from Matrix.ext fun b a => by simp [mul_assoc], Matrix.det_mul_column, ← RingHom.map_det,
      Finset.prod_mul_distrib, ← map_prod, w971198, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ i), show y ^ 2 = algebraMap k M (α : k)⁻¹ * _ from ?_, map_mul]
    · exact mul_le_of_le_one_left' (ok _)
    · have a := congrArg (algebraMap K M) w585370
      have b := (map_ne_zero (algebraMap K M)).2 un.1
      have c : (α : M) ≠ 0 := Nat.cast_ne_zero.2 α0
      rw [map_mul, map_one] at a
      simp only [Matrix.of_apply, Option.elim, hY, map_div₀, map_inv₀, map_natCast]
      field_simp
      rw [mul_assoc, ← w707046, a, mul_one]
  · by_cases n : c = 0
    · simp [n]
    obtain ⟨m, e⟩ : ∃ m, v c = exp m := ⟨_, (exp_log ((v.ne_zero_iff).2 n)).symm⟩
    rw [← q, w247127 c m a e, map_mul, map_pow, map_pow, e, w654060 π p, vj, ← exp_nsmul, ← exp_nsmul, ← exp_add, exp_le_exp, ← exp_zero, exp_le_exp, hτ, nsmul_eq_mul, nsmul_eq_mul]
    rcases w085426 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ceilDiv_zero, Nat.sub_zero, Nat.cast_one, Nat.cast_zero]
      constructor <;> intro <;> linarith
    · have := v952775 α a (Nat.pos_of_ne_zero α0) (a * (j + 1) - m)
      rw [Nat.cast_sub ((ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero α0)).2 (Nat.le_mul_of_pos_left a (Nat.pos_of_ne_zero α0))), Nat.cast_one]
      exact ⟨fun h => by linarith [this.1 (by linarith)], fun h => by linarith [this.2 (by linarith)]⟩
end w258468.w699707.C
