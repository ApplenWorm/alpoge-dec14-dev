import Mathlib
set_option autoImplicit false
namespace GT.w441278
open Polynomial IntermediateField

theorem w630540 {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (O : ValuationSubring L) (h : IsDiscreteValuationRing O) :
    IsDiscreteValuationRing (O.comap (algebraMap K L)) := by
  let f : O.comap (algebraMap K L) →+* O := ((algebraMap K L).comp (O.comap (algebraMap K L)).subtype).codRestrict O fun x => x.2
  have un : ∀ x, IsUnit (f x) → IsUnit x := fun x u => by
    obtain ⟨y, e⟩ := u.exists_right_inv
    have e' : algebraMap K L x * y = 1 := congrArg Subtype.val e
    have x0 : (x : K) ≠ 0 := fun z => by simp [z] at e'
    have m : (x : K)⁻¹ ∈ O.comap (algebraMap K L) := by
      rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_right e']
      exact y.2
    exact IsUnit.of_mul_eq_one ⟨_, m⟩ (Subtype.ext (mul_inv_cancel₀ x0))
  have sr : Subrelation (fun a b : O.comap (algebraMap K L) => DvdNotUnit a b) (InvImage DvdNotUnit f) := fun {a b} q => by
    obtain ⟨a0, c, c1, e⟩ := q
    exact ⟨fun z => a0 (Subtype.ext ((algebraMap K L).injective ((congrArg Subtype.val z).trans (map_zero _).symm))), f c, mt (un c) c1, (congrArg f e).trans (map_mul f a c)⟩
  have wf : WfDvdMonoid (O.comap (algebraMap K L)) := Subrelation.wf sr (InvImage.wf f wellFounded_dvdNotUnit)
  have w835813 : IsPrincipalIdealRing (O.comap (algebraMap K L)) := ((IsBezout.TFAE (R := O.comap (algebraMap K L))).out 4 2).1 wf
  refine { not_a_field' := fun z => IsDiscreteValuationRing.not_isField O ?_ }
  have fl := IsLocalRing.isField_iff_maximalIdeal_eq.2 z
  have al : ∀ x : K, algebraMap K L x ∈ O := fun x => ((O.comap (algebraMap K L)).mem_or_inv_mem x).elim id fun m => by
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨y, e⟩ := fl.mul_inv_cancel (a := ⟨x⁻¹, m⟩) fun q => inv_ne_zero x0 (congrArg Subtype.val q)
    have e' : x⁻¹ * y = 1 := congrArg Subtype.val e
    rw [(inv_mul_eq_one₀ x0).1 e']
    exact y.2
  have w504903 : ∀ x : L, x ∈ O := fun x => by
    obtain ⟨p, m, e⟩ := Algebra.IsIntegral.isIntegral (R := K) x
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := L) (x := x)).1 ⟨p.map ((algebraMap K L).codRestrict O al), m.map _, by
      rw [eval₂_map]
      exact e⟩
    exact y.2
  exact ⟨exists_pair_ne _, mul_comm, fun {a} a0 => ⟨⟨_, w504903 (a : L)⁻¹⟩, Subtype.ext (mul_inv_cancel₀ fun q => a0 (Subtype.ext q))⟩⟩

theorem v807956 {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (P : Ideal R) [P.IsPrime] (h : P ≠ ⊥) :
    ∃ O : ValuationSubring K, IsDiscreteValuationRing O ∧ ∀ x, x ∈ O ↔ ∃ a b : R, b ∉ P ∧ x = algebraMap R K a / algebraMap R K b := by
  let S := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  have d : IsDiscreteValuationRing S := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h S
  have : IsFractionRing S K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl S K
  refine ⟨⟨S.toSubring, fun x => (ValuationRing.isInteger_or_isInteger S x).imp (fun ⟨y, e⟩ => e ▸ y.2) fun ⟨y, e⟩ => e ▸ y.2⟩, d, fun x => ?_⟩
  exact ⟨fun ⟨a, b, m, e⟩ => ⟨a, b, m, e.trans (div_eq_mul_inv _ _).symm⟩, fun ⟨a, b, m, e⟩ => ⟨a, b, m, e.trans (div_eq_mul_inv _ _)⟩⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem v777704 (δ : Derivation k K K) (S : Set K) (Q : Submodule (adjoin k S) K) (h : ∀ x ∈ S, δ x ∈ Q) : ∀ x ∈ adjoin k S, δ x ∈ Q := fun x m => by
  induction m using adjoin_induction with
  | mem x m => exact h x m
  | algebraMap c =>
    rw [δ.map_algebraMap]
    exact zero_mem Q
  | add x y _ _ a b =>
    rw [map_add]
    exact add_mem a b
  | inv x m a =>
    rw [δ.leibniz_inv]
    exact Q.smul_mem ⟨_, neg_mem (pow_mem (inv_mem m) 2)⟩ a
  | mul x y m m' a b =>
    rw [δ.leibniz]
    exact add_mem (Q.smul_mem ⟨x, m⟩ b) (Q.smul_mem ⟨y, m'⟩ a)

section
variable {F : Type} [Field F] [Algebra F K] {t : K}
theorem v485645 (ht : Transcendental F t) (g : F⟮t⟯ = ⊤) (P : Ideal F[X]) [P.IsPrime] (h : P ≠ ⊥) :
    ∃ O : ValuationSubring K, IsDiscreteValuationRing O ∧ ∀ x, x ∈ O ↔ ∃ a b : F[X], b ∉ P ∧ x = aeval t a / aeval t b := by
  let _ := (aeval t : F[X] →ₐ[F] K).toRingHom.toAlgebra
  have : FaithfulSMul F[X] K := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 ht)
  have : IsFractionRing F[X] K := IsFractionRing.of_field _ _ fun x => (mem_adjoin_simple_iff F x).1 (g.ge mem_top)
  exact v807956 P h
theorem v959090 (δ : Derivation k K K) (c : K) (h0 : ∀ f : F, ∃ a : F[X], δ (algebraMap F K f) = c * aeval t a) (h1 : ∃ a : F[X], δ t = c * aeval t a) {P : Ideal F[X]} (hP : P.IsPrime)
    {O : ValuationSubring K} (hO : ∀ x, x ∈ O ↔ ∃ a b : F[X], b ∉ P ∧ x = aeval t a / aeval t b) {x : K} (m : x ∈ O) : ∃ y ∈ O, δ x = c * y := by
  have w613781 : ∀ p : F[X], ∃ a : F[X], δ (aeval t p) = c * aeval t a := fun p => by
    obtain ⟨b, e⟩ := h1
    induction p using Polynomial.induction_on with
    | C f => simpa using h0 f
    | add p q a a' =>
      obtain ⟨a, q⟩ := a
      obtain ⟨a', q'⟩ := a'
      exact ⟨a + a', by rw [map_add, map_add, q, q', map_add, mul_add]⟩
    | monomial n f a =>
      obtain ⟨a, q⟩ := a
      refine ⟨C f * X ^ n * b + X * a, ?_⟩
      rw [pow_succ, ← mul_assoc, map_mul, δ.leibniz, q, aeval_X, e, map_add, map_mul _ _ b, map_mul _ X, aeval_X, smul_eq_mul, smul_eq_mul]
      ring
  obtain ⟨a, b, n, rfl⟩ := (hO x).1 m
  obtain ⟨a', e⟩ := w613781 a
  obtain ⟨b', e'⟩ := w613781 b
  refine ⟨_, (hO _).2 ⟨b * a' - a * b', b ^ 2, mt (hP.mem_of_pow_mem 2) n, rfl⟩, ?_⟩
  rw [δ.leibniz_div, e, e', map_sub, map_mul, map_mul, map_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring
theorem v409239 {n : ℕ} (E : Fin n → Derivation k K K) (c : Fin n → K) {O : ValuationSubring K} (h : ∀ i, ∀ x ∈ O, ∃ y ∈ O, E i x = c i * y) (u : Fin n → O) :
    ∃ y ∈ O, (Matrix.of fun i j => E i (u j)).det = (∏ i, c i) * y := by
  choose y m e using fun i j => h i (u j) (u j).2
  refine ⟨(Matrix.of y).det, ?_, by rw [← Matrix.det_mul_column]; exact congrArg _ (Matrix.ext e)⟩
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => m _ _)
theorem v665726 (ht : Transcendental F t) (g : F⟮t⟯ = ⊤) {n m : ℕ} (E : Fin n → Derivation k K K) (o : Fin n) (hF : ∀ i (f : F), ∃ f' : F, E i (algebraMap F K f) = algebraMap F K f')
    (ho : ∀ f : F, E o (algebraMap F K f) = 0) (hE : ∀ i, E i t = if i = o then 1 else 0) {x : K} (r : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : F, algebraMap F K c ∈ O) → ∃ (a : O) (u : Fin n → O), x = a * (Matrix.of fun i j => E i (u j)).det ^ (m + 1)) : x = 0 := by
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  have ht' : Transcendental F t⁻¹ := mt IsAlgebraic.inv_iff.1 ht
  have g' : F⟮t⁻¹⟯ = ⊤ := top_le_iff.1 (g.ge.trans (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F t⁻¹))))
  have one : ∀ {P : Ideal F[X]}, P.IsPrime → (1 : F[X]) ∉ P := fun h => (Ideal.ne_top_iff_one _).1 h.ne_top
  have nz : ∀ {τ : K}, Transcendental F τ → ∀ {b : F[X]}, b ≠ 0 → aeval τ b ≠ 0 := fun h b n z => h ⟨b, n, z⟩
  by_contra x0
  let I : Ideal F[X] :=
    { carrier := {b | ∃ a : F[X], x * aeval t b = aeval t a}
      add_mem' := fun ⟨a, e⟩ ⟨a', e'⟩ => ⟨a + a', by rw [map_add, mul_add, e, e', map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c b ⟨a, e⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, mul_left_comm, e, map_mul]⟩ }
  obtain ⟨A, hA⟩ : (1 : F[X]) ∈ I := by_contra fun n => by
    obtain ⟨P, p, l⟩ := I.exists_le_maximal ((Ideal.ne_top_iff_one _).2 n)
    have := p.isPrime
    obtain ⟨O, d, hO⟩ := v485645 ht g P fun z => by
      obtain ⟨a, b, e⟩ := (mem_adjoin_simple_iff F x).1 (g.ge mem_top)
      have w277002 : b ≠ 0 := fun q => x0 (by simp [e, q])
      exact w277002 ((l.trans_eq z) ⟨a, by rw [e, div_mul_cancel₀ _ (nz ht w277002)]⟩)
    obtain ⟨a, u, e⟩ := r O d fun c => (hO _).2 ⟨C c, 1, one this, by simp⟩
    obtain ⟨y, hy, q⟩ := v409239 E 1 (fun i _ => v959090 (E i) 1 (fun f => (hF i f).elim fun f' w => ⟨C f', by simp [w]⟩) ⟨if i = o then 1 else 0, by
      rw [hE]
      split_ifs <;> simp⟩ this hO) u
    have : x ∈ O := by
      rw [e, q]
      exact mul_mem a.2 (pow_mem (mul_mem (by simp) hy) _)
    obtain ⟨a, b, nb, e⟩ := (hO x).1 this
    exact nb (l ⟨a, by rw [e, div_mul_cancel₀ _ (nz ht (ne_of_mem_of_not_mem P.zero_mem nb).symm)]⟩)
  rw [map_one, mul_one] at hA
  have p := (Ideal.span_singleton_prime X_ne_zero).2 (prime_X (R := F))
  obtain ⟨O, d, hO⟩ := v485645 ht' g' (Ideal.span {X}) (by simp)
  obtain ⟨a, u, e⟩ := r O d fun c => (hO _).2 ⟨C c, 1, one p, by simp⟩
  obtain ⟨y, hy, q⟩ := v409239 E (fun i => if i = o then t⁻¹ else 1) (fun i _ => v959090 (E i) _ (fun f => by
    split_ifs with h
    · exact ⟨0, by simp [h, ho]⟩
    · exact (hF i f).elim fun f' w => ⟨C f', by simp [w]⟩) (by
    rw [Derivation.leibniz_inv, hE]
    split_ifs
    · exact ⟨-X, by simp [sq]⟩
    · exact ⟨0, by simp⟩) p hO) u
  rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ o)] at q
  obtain ⟨a', b, nb, w⟩ := (hO _).1 (mul_mem (mul_mem a.2 (pow_mem (mul_mem ((hO t⁻¹).2 ⟨X, 1, one p, by simp⟩) hy) m)) hy)
  let _ := invertibleOfNonzero t0
  have v := eval₂_reverse_mul_pow (algebraMap F K) t A
  rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← hA, e, q, pow_succ, ← eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ t0), ← inv_pow] at v
  have : A.reverse * b = X * (a' * X ^ A.natDegree) := transcendental_iff_injective.1 ht' (by
    rw [map_mul, map_mul, map_mul, map_pow, aeval_X, v, ← (eq_div_iff (nz ht' (ne_of_mem_of_not_mem (Ideal.zero_mem _) nb).symm)).1 w]
    ring)
  refine ((prime_X.dvd_or_dvd ⟨_, this⟩).resolve_right (mt Ideal.mem_span_singleton.2 nb) |> X_dvd_iff.1 |> absurd) ?_
  rw [coeff_zero_reverse]
  exact leadingCoeff_ne_zero.2 fun z => x0 (by rw [hA, z, map_zero])
end

theorem w537118 {n : ℕ} (δ : Fin n → Derivation k K K) (y : K) : (∑ l, δ l) y = ∑ l, δ l y :=
  (congrFun (map_sum Derivation.coeFnAddMonoidHom δ Finset.univ) y).trans (Finset.sum_apply _ _ _)
theorem gen (F : IntermediateField k K) (t : K) {S : Set K} (g : adjoin k S = ⊤) (h : ∀ x ∈ S, x = t ∨ x ∈ F) : F⟮t⟯ = ⊤ := by
  have l : adjoin k S ≤ F⟮t⟯.restrictScalars k := adjoin_le_iff.2 fun x m => (mem_restrictScalars k).2 (by
    rcases h x m with rfl | q
    exacts [mem_adjoin_simple_self F x, IntermediateField.algebraMap_mem F⟮t⟯ ⟨x, q⟩])
  exact top_le_iff.1 fun y _ => (mem_restrictScalars k).1 (l (g.ge mem_top))
theorem w117377 {n m : ℕ} (o : Fin n) {s : Fin n → K} (hs : AlgebraicIndependent k s) (g : adjoin k (Set.range s) = ⊤) (D E : Fin n → Derivation k K K)
    (hE : ∀ i j, E i (s j) = if i = j then 1 else 0) {z : Fin n → K} (hz : (Matrix.of fun i j => D i (z j)) = 1) {x : K} (r : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) → ∃ (a : O) (u : Fin n → O), x = a * (Matrix.of fun i j => D i (u j)).det ^ (m + 1)) : x = 0 := by
  have ch : ∀ i y, D i y = ∑ l, D i (s l) * E l y := fun i y => by
    have := v777704 (D i - ∑ l, D i (s l) • E l) (Set.range s) ⊥ (Set.forall_mem_range.2 fun j => by simp [w537118, hE]) y (g.ge mem_top)
    simpa [w537118, sub_eq_zero] using this
  have w707046 : ∀ u : Fin n → K, (Matrix.of fun i j => D i (u j)).det = (Matrix.of fun i l => D i (s l)).det * (Matrix.of fun l j => E l (u j)).det := fun u => by
    rw [← Matrix.det_mul]
    exact congrArg _ (Matrix.ext fun i j => ch i (u j))
  have w271445 : (Matrix.of fun i l => D i (s l)).det ≠ 0 := left_ne_zero_of_mul_eq_one ((w707046 z).symm.trans (by rw [hz, Matrix.det_one]))
  refine (div_eq_zero_iff.1 (v665726 (F := adjoin k (s '' {o}ᶜ)) (t := s o) (m := m) (x := x / (Matrix.of fun i l => D i (s l)).det ^ (m + 1))
    (transcendental_adjoin_iff.2 (hs.transcendental_adjoin (by simp))) ?_ E o (fun i f => ?_) (fun f => ?_) (fun i => hE i o) fun O d c => ?_)).resolve_right (pow_ne_zero _ w271445)
  · exact gen _ _ g (Set.forall_mem_range.2 fun j => (em (j = o)).imp (congrArg s) fun h => subset_adjoin _ _ ⟨j, h, rfl⟩)
  · obtain ⟨f', e⟩ := Submodule.mem_one.1 (v777704 (E i) _ 1 (Set.forall_mem_image.2 fun j _ => by
      rw [hE]
      split_ifs
      exacts [Submodule.mem_one.2 ⟨1, map_one _⟩, zero_mem _]) f f.2)
    exact ⟨f', e.symm⟩
  · exact v777704 (E o) _ ⊥ (Set.forall_mem_image.2 fun j h => (hE o j).trans (if_neg (Ne.symm h))) f f.2
  · obtain ⟨a, u, e⟩ := r O d fun b => c (algebraMap k _ b)
    exact ⟨a, u, by rw [e, w707046, mul_pow, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ w271445)]⟩
theorem v048702 {ι κ : Type} {s : ι → K} (hs : AlgebraicIndependent k s) (g : adjoin k (Set.range s) = ⊤) {z : κ → K} (b : IsTranscendenceBasis k z) : Nonempty (κ ≃ ι) :=
  Cardinal.eq.1 (b.cardinalMk_eq (hs.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1
    ⟨fun x => isAlgebraic_algebraMap (⟨x, g.ge mem_top⟩ : adjoin k (Set.range s))⟩)))
theorem v940843 {ι : Type} {s : ι → K} (hs : AlgebraicIndependent k s) : ∃ s' : ι → adjoin k (Set.range s), AlgebraicIndependent k s' ∧ adjoin k (Set.range s') = ⊤ :=
  ⟨fun i => ⟨s i, subset_adjoin _ _ ⟨i, rfl⟩⟩, AlgebraicIndependent.of_comp (adjoin k (Set.range s)).val hs, lift_injective _ (by
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl)⟩
theorem tow {E E' : IntermediateField k K} (l : E ≤ E') (fg : E'.FG) (al : ∀ a ∈ E', IsAlgebraic E a) : (⊤ : IntermediateField k E').FG ∧
    ∃ _ : Algebra E E', IsScalarTower k E E' ∧ Algebra.IsAlgebraic E E' := by
  let _ := (inclusion l).toRingHom.toAlgebra
  have : IsScalarTower E E' K := .of_algebraMap_eq fun _ => rfl
  exact ⟨fg_top_iff.2 (essFiniteType_iff.2 fg), _, .of_algebraMap_eq fun _ => Subtype.ext rfl,
    ⟨fun a => (isAlgebraic_algebraMap_iff (algebraMap E' K).injective).1 (al a a.2)⟩⟩
theorem v072991 {K' ι : Type} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [Algebra.IsAlgebraic K K'] {z : ι → K} (b : IsTranscendenceBasis k z) :
    IsTranscendenceBasis k (algebraMap K K' ∘ z) ∧ AlgebraicIndependent K (Empty.elim : Empty → K') := ⟨b.algebraMap_comp, algebraicIndependent_empty_type⟩
end GT.w441278
