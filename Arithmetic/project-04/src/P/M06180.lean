import P.M32657
set_option autoImplicit false

noncomputable section
namespace w258468.w660885.C
open IntermediateField Set
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem up {A B : Type} [Field A] [Field B] [Algebra A K] [Algebra B K] (h : ∀ a : A, algebraMap A K a ∈ range (algebraMap B K)) {x : K} (a : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨R, n, z⟩ := a
  obtain ⟨Q, e⟩ := (Polynomial.mem_lifts (f := algebraMap B K) (R.map (algebraMap A K))).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => by rw [Polynomial.coeff_map]; exact h _)
  exact ⟨Q, fun q => Polynomial.map_ne_zero n (e.symm.trans (by rw [q, Polynomial.map_zero])), by rw [← Polynomial.eval_map_algebraMap, e, Polynomial.eval_map_algebraMap, z]⟩
theorem up' {A : IntermediateField k K} {S : Set K} {t : K} (s : S ⊆ insert t A) {x : K} (a : IsAlgebraic (adjoin k S) x) : IsAlgebraic A⟮t⟯ x :=
  up (fun y => ⟨⟨y, (adjoin_le_iff (T := A⟮t⟯.restrictScalars k)).2 (s.trans (insert_subset (mem_adjoin_simple_self A t) fun z m => A⟮t⟯.algebraMap_mem ⟨z, m⟩)) y.2⟩, rfl⟩) a
theorem w389279 {t : K} (h : ∀ x : K, IsAlgebraic k⟮t⟯ x) : ¬ 2 ≤ Algebra.trdeg k K := fun l => by
  have : Algebra.IsAlgebraic (Algebra.adjoin k {t}) K := ⟨fun x => isAlgebraic_adjoin_iff.1 (h x)⟩
  have := l.trans (Algebra.IsAlgebraic.trdeg_le_cardinalMk k {t})
  norm_num at this
def w220534 (η : Derivation k K K) : IntermediateField k K where
  carrier := {a | η a = 0}
  mul_mem' := fun {a b} (p : η a = 0) (q : η b = 0) => show η (a * b) = 0 by simp [p, q]
  add_mem' := fun {a b} (p : η a = 0) (q : η b = 0) => show η (a + b) = 0 by simp [p, q]
  algebraMap_mem' := η.map_algebraMap
  inv_mem' := fun a (p : η a = 0) => show η a⁻¹ = 0 by simp [η.leibniz_inv, p]
def v957874 (η : Derivation k K K) : Derivation (w220534 η) K K :=
  .mk' ⟨⟨η, η.map_add⟩, fun a b => show η (a * b) = a * η b by simp [show η a = 0 from a.2]⟩ η.leibniz
variable [CharZero k]
theorem w684590 {η : Derivation k K K} {S : Set K} (a : ∀ x : K, IsAlgebraic (adjoin k S) x) (h : ∀ s ∈ S, η s = 0) : η = 0 := Derivation.ext fun x => by
  have i := (up (A := adjoin k S) (B := w220534 η) (fun y => ⟨⟨y, (adjoin_le_iff (T := w220534 η)).2 (fun s m => h s m) y.2⟩, rfl⟩) (a x)).isIntegral
  have := algebraRat.charZero (w220534 η)
  have e := (v957874 η).map_aeval (minpoly (w220534 η) x) x
  rw [minpoly.aeval, map_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ x))
theorem w117377 {δ : Derivation k K K} {t x : K} {l : k} (a : ∀ y : K, IsAlgebraic k⟮t⟯ y) (t0 : t ≠ 0) (x0 : x ≠ 0) (ht : δ t = t) (hx : δ x = algebraMap k K l * x) : ∃ q : ℚ, l = q := by
  by_contra! n
  have li := Module.End.eigenvectors_linearIndependent' δ.toLinearMap (fun α : Fin 2 →₀ ℕ => (α 0 : k) + α 1 * l) (fun α β e => by
    have e : (α 0 : k) + α 1 * l = β 0 + β 1 * l := e
    have b : α 1 = β 1 := by_contra fun b => n ((β 0 - α 0) / (α 1 - β 1)) (by
      push_cast
      rw [eq_div_iff (sub_ne_zero.2 (Nat.cast_injective.ne b))]
      linear_combination e)
    rw [b, add_left_inj, Nat.cast_inj] at e
    exact Finsupp.ext (Fin.forall_fin_two.2 ⟨e, b⟩)) (fun α => t ^ α 0 * x ^ α 1) fun α => ⟨Module.End.mem_eigenspace_iff.2 (by
      have p : ∀ (y c : K) (m : ℕ), δ y = c * y → δ (y ^ m) = m * c * y ^ m := fun y c m h => by
        cases m <;> simp [h]
        ring
      show δ _ = _
      rw [δ.leibniz, p x _ _ hx, p t 1 _ (ht.trans (one_mul t).symm), smul_eq_mul, smul_eq_mul, Algebra.smul_def, map_add, map_mul, map_natCast, map_natCast]
      ring), mul_ne_zero (pow_ne_zero _ t0) (pow_ne_zero _ x0)⟩
  have w465623 : AlgebraicIndependent k ![t, x] := algebraicIndependent_iff.2 fun P h => MvPolynomial.ext _ _ fun α => by_contra fun z =>
    z (linearIndependent_iff'.1 li P.support (fun α => P.coeff α) (by
      rw [← h, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Algebra.smul_def]) α (MvPolynomial.mem_support_iff.2 z))
  exact w389279 a (by simpa using w465623.cardinalMk_le_trdeg)
theorem v343061 {δ : Derivation k K K} {t x l : K} (a : ∀ y : K, IsAlgebraic (w220534 δ)⟮t⟯ y) (t0 : t ≠ 0) (x0 : x ≠ 0) (ht : δ t = t) (hx : δ x = l * x) (hl : δ l = 0) : ∃ q : ℚ, l = q :=
  have := algebraRat.charZero (w220534 δ)
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  (w117377 (δ := v957874 δ) (l := ⟨l, hl⟩) a t0 x0 ht hx).imp fun q e => by exact (congrArg (algebraMap (w220534 δ) K) e).trans (map_ratCast _ q)
omit [CharZero k] in
theorem w059844 (w676138 : w803620.w846000) : w803620.w558847 fun k K σ _ _ _ _ _ ξ D => ∀ J ≠ (0 : K), ∀ i₀, let γ := fun i => ξ i * D i J / J; 2 ≤ Algebra.trdeg (adjoin k (range γ)) K →
    ∃ a ≠ (0 : σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : K) * γ i = c := by
  intro k K _ _ _ _ fg σ _ _ ξ D w357546 J w847787 i₀ γ two
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have w397484 : ∀ x : K, IsAlgebraic (adjoin k (range ξ)) x := w357546.tb.isAlgebraic_field.isAlgebraic
  have w988070 : ∀ j, ξ j ≠ 0 := fun j => w357546.tb.1.ne_zero j
  obtain ⟨T, l, w382937⟩ := Finite.exists_le_maximal (p := fun T : Set σ => ¬ ∀ x : K, IsAlgebraic (adjoin k (range γ ∪ ξ '' T)) x) (a := {i₀}) fun h =>
    w389279 (fun x => up' (t := ξ i₀) (union_subset ((subset_adjoin k _).trans (subset_insert _ _)) (by simp)) (h x)) two
  obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
    by_contra! h
    exact w382937.1 fun x => up (A := adjoin k (range ξ)) (fun y => ⟨⟨y, adjoin.mono k _ _ (range_subset_iff.2 fun j => .inr ⟨j, h j, rfl⟩) y.2⟩, rfl⟩) (w397484 x)
  have w465623 : ∀ x : K, IsAlgebraic (adjoin k (range γ ∪ ξ '' insert i T)) x := by_contra fun h => hi (w382937.2 h (subset_insert i T) (mem_insert i T))
  have w020604 : ∀ A : IntermediateField k K, range γ ∪ ξ '' T ⊆ A → ∀ x : K, IsAlgebraic A⟮ξ i⟯ x := fun A s x =>
    up' (by rw [image_insert_eq, union_insert]; exact insert_subset_insert s) (w465623 x)
  obtain ⟨δ, δ0, w930011⟩ : ∃ δ : Derivation k K K, (∀ s ∈ range γ ∪ ξ '' T, δ s = 0) ∧ δ (ξ i) = ξ i := by
    have a := w020604 _ (subset_adjoin k _)
    have tr : Transcendental (adjoin k (range γ ∪ ξ '' T)) (ξ i) := fun h => w382937.1 fun x => have := isAlgebraic_adjoin_simple h.isIntegral; (a x).restrictScalars _
    obtain ⟨D', f', -⟩ := (w676138 (adjoin k (range γ ∪ ξ '' T)) K (IntermediateField.FG.of_restrictScalars (K := k) w357546.fg) Unit (fun _ => ξ i)
      ((algebraicIndependent_unique_type_iff.2 tr).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => isAlgebraic_adjoin_iff.1 (by rw [range_const]; exact a x)⟩)).1
    exact ⟨ξ i • (D' ()).restrictScalars k, fun s m => (congrArg (ξ i * ·) ((D' ()).map_algebraMap ⟨s, subset_adjoin k _ m⟩)).trans (mul_zero _),
      (congrArg (ξ i * ·) (f'.dual () ())).trans (mul_one _)⟩
  obtain ⟨θ, w013570, w332740⟩ : ∃ θ : σ → Derivation k K K, (∀ a b, θ a (ξ b) = if a = b then ξ b else 0) ∧ ∀ a, γ a = θ a J / J :=
    ⟨fun a => ξ a • D a, fun a b => by rw [Derivation.smul_apply, w357546.dual]; split_ifs with e <;> simp [*], fun _ => rfl⟩
  clear_value γ
  have ev : ∀ (c : σ → K) x, (∑ j, c j • θ j) x = ∑ j, c j * θ j x := fun c x => by simp
  have w058010 : ∀ (c : σ → K) b, (∑ j, c j • θ j) (ξ b) = c b * ξ b := fun c b => by simp [ev, w013570]
  have ex : ∀ (η : Derivation k K K) x, η x = ∑ j, η (ξ j) / ξ j * θ j x := fun η x => by
    rw [← ev, ← sub_eq_zero, ← Derivation.sub_apply, w684590 (η := η - _) w397484 (forall_mem_range.2 fun j => by rw [Derivation.sub_apply, w058010, div_mul_cancel₀ _ (w988070 j), sub_self]), Derivation.zero_apply]
  have w419095 : ∀ a b, θ a (γ b) = θ b (γ a) := fun a b => by
    have z : ⁅θ a, θ b⁆ J = 0 := by
      rw [w684590 (η := ⁅θ a, θ b⁆) w397484 (forall_mem_range.2 fun j => by by_cases p : a = j <;> by_cases q : b = j <;> simp [Derivation.commutator_apply, w013570, p, q]), Derivation.zero_apply]
    rw [Derivation.commutator_apply, sub_eq_zero] at z
    rw [w332740, w332740, Derivation.leibniz_div, Derivation.leibniz_div, z, smul_eq_mul (θ b J), smul_eq_mul (θ a J), mul_comm (θ b J)]
  obtain ⟨c, hc⟩ : ∃ c : σ → K, ∀ j, c j = δ (ξ j) / ξ j := ⟨_, fun _ => rfl⟩
  have w608897 : ∀ j, δ (γ j) = 0 := fun j => δ0 _ (.inl ⟨j, rfl⟩)
  have w747348 : ∀ a, ∑ j, c j * θ a (γ j) = 0 := fun a => by rw [← w608897 a, ex δ]; simp only [hc, w419095 a]
  have w583709 : ∀ η : Derivation k K K, ∑ j, c j * η (γ j) = 0 := fun η => by
    rw [Finset.sum_congr rfl fun j _ => (congrArg (c j * ·) (ex η (γ j))).trans (Finset.mul_sum _ _ _), Finset.sum_comm]
    exact Finset.sum_eq_zero fun a _ => by simp only [mul_left_comm (c _), ← Finset.mul_sum, w747348, mul_zero]
  have w908345 : ∀ j ∈ T, c j = 0 := fun j m => by rw [hc, δ0 _ (.inr ⟨j, m, rfl⟩), zero_div]
  have ci : c i = 1 := by rw [hc, w930011, div_self (w988070 i)]
  have w571899 : ∀ j, δ (c j) = 0 := fun j => by
    have z := w058010 (fun j => δ (c j)) j
    rw [w684590 (η := ∑ j, δ (c j) • θ j) w465623, Derivation.zero_apply] at z
    · exact (mul_eq_zero.1 z.symm).resolve_right (w988070 j)
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl | m, rfl⟩)
    · have p := congrArg δ (w747348 a)
      have q := w583709 ⁅δ, θ a⁆
      simp only [Derivation.commutator_apply, w608897, map_zero, sub_zero] at q
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, q, zero_add, map_zero] at p
      rw [ev, ← p]
      exact Finset.sum_congr rfl fun j _ => by rw [w419095, mul_comm]
    · rw [w058010, ci, Derivation.map_one_eq_zero, zero_mul]
    · rw [w058010, w908345 a m, map_zero, zero_mul]
  have r := fun {x l : K} => v343061 (x := x) (l := l) (w020604 (w220534 δ) δ0) (w988070 i)
  choose q hq using fun j => r (w988070 j) w930011 (by rw [hc, div_mul_cancel₀ _ (w988070 j)]) (w571899 j)
  obtain ⟨q', hq'⟩ := r (l := ∑ j, c j * γ j) w847787 w930011 (by
    rw [ex δ J, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [w332740, hc, mul_assoc, div_mul_cancel₀ _ w847787]) (by simp [w608897, w571899])
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (fun o : Option σ => o.elim q' q)
  choose a ha using hN
  replace ha : ∀ o, (a o : K) = (N : ℤ) * ((o.elim q' q : ℚ) : K) := fun o => by simpa using congrArg (Rat.cast : ℚ → K) (ha o)
  have h1 : ∀ j, (a (some j) : K) = (N : ℤ) * c j := fun j => by rw [ha, hq]; rfl
  refine ⟨a ∘ some, fun z => nonZeroDivisors.coe_ne_zero N (Int.cast_injective (α := K) ?_), a none, Int.cast_injective (α := K) ?_, ?_⟩
  · rw [← mul_one ((N : ℤ) : K), ← ci, ← h1, show a (some i) = 0 from congrFun z i]
  · rw [Function.comp_apply, h1, w908345 i₀ (l rfl), mul_zero, Int.cast_zero]
  · rw [ha, show ((Option.elim none q' q : ℚ) : K) = _ from hq'.symm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Function.comp_apply, h1, mul_assoc]
end w258468.w660885.C
