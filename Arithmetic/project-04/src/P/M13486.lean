import Mathlib
set_option autoImplicit false
noncomputable section
namespace w258468.w186993.S
open MvPolynomial IntermediateField Set Module
variable {k L M σ τ ι : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
theorem opt (v : τ → L) (a : L) (G : MvPolynomial (Option τ) k) : aeval (fun o : Option τ => o.elim a v) G = (optionEquivLeft k τ G).eval₂ (aeval v).toRingHom a := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [optionEquivLeft_C]
  | add p q u v => simp only [map_add, Polynomial.eval₂_add, u, v]
  | mul_X p i u => cases i <;> simp [u, optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem v780494 [Finite τ] {v : τ → L} {a : L} (h : AlgebraicIndependent k v) {R : MvPolynomial (Option τ) k} (p : Prime R) (z : aeval (fun o : Option τ => o.elim a v) R = 0) :
    (∀ P, aeval (fun o : Option τ => o.elim a v) P = 0 → R ∣ P) ∧ R.degreeOf none = (minpoly (adjoin k (range v)) a).natDegree := by
  classical
  let _ := (aeval (R := k) fun i => (⟨v i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range v))).toAlgebra
  have c : ∀ P : MvPolynomial τ k, (algebraMap _ (adjoin k (range v)) P : L) = aeval v P := fun P => comp_aeval_apply _ (adjoin k (range v)).val P
  have : FaithfulSMul (MvPolynomial τ k) (adjoin k (range v)) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun P Q e => h ((c P).symm.trans ((congrArg _ e).trans (c Q)))
  have : IsFractionRing (MvPolynomial τ k) (adjoin k (range v)) := .of_field _ _ fun x => by
    obtain ⟨r, s, e⟩ := (mem_adjoin_range_iff k v x).1 x.2
    exact ⟨r, s, Subtype.ext (by rw [e, ← c, ← c]; rfl)⟩
  have e : ∀ G, Polynomial.aeval a ((optionEquivLeft k τ G).map (algebraMap _ (adjoin k (range v)))) = aeval (fun o : Option τ => o.elim a v) G := fun G => by
    rw [opt, Polynomial.aeval_def, Polynomial.eval₂_map]
    exact congrArg (Polynomial.eval₂ · a _) (RingHom.ext c)
  have i := p.irreducible.map (optionEquivLeft k τ)
  have q := i.isPrimitive fun d => i.ne_zero (by
    rw [opt, Polynomial.eq_C_of_natDegree_eq_zero d, Polynomial.eval₂_C] at z
    rw [Polynomial.eq_C_of_natDegree_eq_zero d, h.eq_zero_of_aeval_eq_zero _ z, map_zero])
  have i' := (q.irreducible_iff_irreducible_map_fraction_map (K := adjoin k (range v))).1 i
  have m := minpoly.eq_of_irreducible i' ((e R).trans z)
  refine ⟨fun P u => (map_dvd_iff (optionEquivLeft k τ)).1 (q.dvd_of_fraction_map_dvd_fraction_map ((Dvd.intro _ m).trans (minpoly.dvd _ a ((e P).trans u)))), ?_⟩
  rw [← m, Polynomial.natDegree_mul_leadingCoeff_inv _ i'.ne_zero, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _), natDegree_optionEquivLeft]
theorem w029846 [Fintype τ] (p q : τ → MvPolynomial ι k) {ξ : ι → L} {x : ι → M} (h : ∀ P : MvPolynomial ι k, aeval ξ P = 0 → aeval x P = 0) (n : ∀ i, aeval x (q i) ≠ 0) {G : MvPolynomial τ k}
    (z : aeval (fun i => aeval ξ (p i) / aeval ξ (q i)) G = 0) : aeval (fun i => aeval x (p i) / aeval x (q i)) G = 0 := by
  obtain ⟨H, s, s0, e, e'⟩ : ∃ H s : MvPolynomial ι k, aeval x s ≠ 0 ∧ aeval ξ H = aeval ξ s * aeval (fun i => aeval ξ (p i) / aeval ξ (q i)) G ∧
      aeval x H = aeval x s * aeval (fun i => aeval x (p i) / aeval x (q i)) G := by
    clear z
    induction G using MvPolynomial.induction_on with
    | C c => exact ⟨C c, 1, by simp⟩
    | add a b u v =>
      obtain ⟨H, s, s0, e, e'⟩ := u
      obtain ⟨H', t, t0, f, f'⟩ := v
      refine ⟨H * t + H' * s, s * t, by simp [s0, t0], ?_, ?_⟩ <;> simp only [map_add, map_mul, e, e', f, f'] <;> ring
    | mul_X a i u =>
      obtain ⟨H, s, s0, e, e'⟩ := u
      have := n i
      have := mt (h _) this
      refine ⟨H * p i, s * q i, by simp [s0, n i], ?_, ?_⟩ <;> simp only [map_mul, aeval_X, e, e'] <;> field_simp
  exact (mul_eq_zero.1 (e'.symm.trans (h H (by rw [e, z, mul_zero])))).resolve_left s0
variable [Fintype ι] [IsAlgClosed k] [CharZero k] {c B : ℕ} {T : Set (MvPolynomial ι k)} {ξ : ι → L}
  (iso : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (T : Set (MvPolynomial ι Ω)), (∀ A ∈ T, A.totalDegree ≤ c) →
    {x ∈ {x : ι → Ω | ∀ A ∈ T, eval x A = 0} | ∃ q, eval x q ≠ 0 ∧ ∀ x' ∈ {x : ι → Ω | ∀ A ∈ T, eval x A = 0}, eval x' q ≠ 0 → x' = x}.encard ≤ B)
  (w277076 : ∀ A ∈ T, A.totalDegree ≤ c) (h : ∀ P, aeval ξ P = 0 ↔ ∀ x, (∀ A ∈ T, eval x A = 0) → eval x P = 0) (top : adjoin k (range ξ) = ⊤)
omit [CharZero k] in
include h in
theorem w308860 [Fintype τ] {p q : τ → MvPolynomial ι k} (al : Algebra.IsAlgebraic (Algebra.adjoin k (range fun i => aeval ξ (p i) / aeval ξ (q i))) L) {y : τ → M} (ind : AlgebraicIndependent k y) :
    {x : ι → M | ((∀ A ∈ T, aeval x A = 0) ∧ ∀ i, aeval x (p i) = y i * aeval x (q i)) ∧ ∀ i, aeval x (q i) ≠ 0}.Finite := by
  have : ∀ j, ∃ G : MvPolynomial (Option τ) k, aeval (fun o : Option τ => o.elim (ξ j) fun i => aeval ξ (p i) / aeval ξ (q i)) G = 0 ∧ G ≠ 0 := fun j => by
    by_contra! n
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 n)).2 (al.isAlgebraic _)
  choose G g1 w586492 using this
  refine (Finite.pi' fun j => Polynomial.finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff (f := (aeval y).toRingHom) ind).2
    ((map_ne_zero_iff _ (optionEquivLeft k τ).injective).2 (w586492 j)))).subset fun x m j => ?_
  have le : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] M) := Ideal.span_le.2 m.1.1
  have := w029846 (ξ := ξ) (x := x) (fun o : Option τ => o.elim (X j) p) (·.elim 1 q) (fun P z => ((RingHom.ker_isPrime _).isRadical.radical_le_iff.2 le)
    ((vanishingIdeal_zeroLocus_eq_radical (K := k) (Ideal.span T)).le fun y s => (h P).1 z y fun A t => s A (Ideal.subset_span t))) (by rintro (_ | i) <;> simp [m.2]) (G := G j)
    (Eq.trans (congrArg (aeval · (G j)) (funext (by rintro (_ | i) <;> simp))) (g1 j))
  rw [mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map, ← opt]
  exact Eq.trans (congrArg (aeval · (G j)) (funext (by rintro (_ | i) <;> simp [m.1.2, m.2]))) this
omit [Fintype ι] in
theorem w454632 {Y : Set (ι → M)} (f : Y.Finite) (x : ι → M) : ∃ l, eval x l ≠ 0 ∧ ∀ y ∈ Y, eval y l ≠ 0 → y = x := by
  have sp : ∀ y : ι → M, ∃ l, eval x l ≠ 0 ∧ (eval y l ≠ 0 → y = x) := fun y => by
    by_cases s : x = y
    · exact ⟨1, by simp, fun _ => s.symm⟩
    obtain ⟨j, s⟩ := Function.ne_iff.1 s
    exact ⟨X j - C (y j), by simpa [sub_eq_zero] using s, by simp⟩
  choose l w702372 l1 using sp
  refine ⟨∏ y ∈ f.toFinset, l y, (map_prod _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun y _ => w702372 y), fun y m s => ?_⟩
  exact l1 y (Finset.prod_ne_zero_iff.1 ((map_prod _ _ _).symm.trans_ne s) y (f.mem_toFinset.2 m))
include iso w277076 h in
theorem w361913 [Fintype τ] {E : Type} [Field E] [Algebra k E] [Algebra E L] [IsScalarTower k E L] [FiniteDimensional E L] (top : adjoin E (range ξ) = ⊤) {u : τ → E} {p q : τ → MvPolynomial ι k}
    (dp : ∀ i, (p i).totalDegree ≤ c) (dq : ∀ i, (q i).totalDegree ≤ c) (q0 : ∀ i, aeval ξ (q i) ≠ 0) (e : ∀ i, algebraMap E L (u i) = aeval ξ (p i) / aeval ξ (q i))
    (w542239 : AlgebraicIndependent k u) (al : Algebra.IsAlgebraic (Algebra.adjoin k (range fun i => aeval ξ (p i) / aeval ξ (q i))) L) : finrank E L ≤ B := by
  have := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨Ω, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E Ω) (_ : Algebra k Ω) (_ : IsScalarTower k E Ω), IsAlgClosed Ω :=
    ⟨AlgebraicClosure E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have fin := w308860 h al (w542239.map' (f := IsScalarTower.toAlgHom k E Ω) (algebraMap E Ω).injective)
  have w293545 : ∀ A : MvPolynomial ι k, (map (algebraMap k Ω) A).totalDegree ≤ A.totalDegree := fun A => Finset.sup_mono (support_map_subset _ _)
  obtain ⟨T', d, eT⟩ : ∃ T' : Set (MvPolynomial ι Ω), (∀ A ∈ T', A.totalDegree ≤ c) ∧ ∀ x, (∀ A ∈ T', eval x A = 0) ↔
      (∀ A ∈ T, aeval x A = 0) ∧ ∀ i, aeval x (p i) = algebraMap E Ω (u i) * aeval x (q i) := by
    refine ⟨map (algebraMap k Ω) '' T ∪ range fun i => map (algebraMap k Ω) (p i) - C (algebraMap E Ω (u i)) * map (algebraMap k Ω) (q i), ?_, fun x => ?_⟩
    · rintro _ (⟨A, m, rfl⟩ | ⟨i, rfl⟩)
      exacts [(w293545 A).trans (w277076 A m), (totalDegree_sub _ _).trans (max_le ((w293545 _).trans (dp i)) ((totalDegree_mul _ _).trans (by simpa using (w293545 _).trans (dq i))))]
    · simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, map_sub, map_mul, eval_map, eval_C, aeval_def, sub_eq_zero]
  have ev : ∀ (φ : L →ₐ[E] Ω) (P : MvPolynomial ι k), aeval (φ ∘ ξ) P = φ (aeval ξ P) := fun φ P => (comp_aeval_apply ξ (φ.restrictScalars k) P).symm
  have inj : Function.Injective fun φ : L →ₐ[E] Ω => φ ∘ ξ := fun φ ψ s => AlgHom.ext fun x => DFunLike.congr_fun
    (algHom_ext_of_eq_adjoin E top.symm (φ₁ := φ.comp (val ⊤)) (φ₂ := ψ.comp (val ⊤)) (by rintro _ ⟨j, rfl⟩; exact congrFun s j)) ⟨x, mem_top⟩
  refine Nat.cast_le.1 (le_trans ?_ (iso Ω T' d))
  rw [← AlgHom.card E L Ω, ← ENat.card_eq_coe_fintype_card, ← encard_univ]
  refine encard_le_encard_of_injOn (fun φ _ => ⟨(eT _).2 ⟨fun A m => by rw [ev, (h A).2 fun x s => s A m, map_zero],
    fun i => by rw [ev, ev, ← φ.commutes, ← map_mul, e, div_mul_cancel₀ _ (q0 i)]⟩, ?_⟩) inj.injOn
  obtain ⟨l, w702372, l1⟩ := w454632 fin (φ ∘ ξ)
  refine ⟨map (algebraMap k Ω) (∏ i, q i) * l, ?_, fun y m s => ?_⟩
  · rw [map_mul, eval_map, ← aeval_def, ev, map_prod]
    exact mul_ne_zero ((map_ne_zero φ).2 (Finset.prod_ne_zero_iff.2 fun i _ => q0 i)) w702372
  · rw [map_mul, eval_map, ← aeval_def, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at s
    exact l1 y ⟨(eT y).1 m, fun i => s.1 i (Finset.mem_univ i)⟩ s.2
include iso w277076 h top
theorem v957260 [Finite τ] {v : τ → L} (tb : IsTranscendenceBasis k v)
    (r : ∀ i, ∃ p q : MvPolynomial ι k, p.totalDegree ≤ c ∧ q.totalDegree ≤ c ∧ aeval ξ q ≠ 0 ∧ aeval ξ p / aeval ξ q = v i) (a : L) : (minpoly (adjoin k (range v)) a).natDegree ≤ B := by
  have := Fintype.ofFinite τ
  choose p q dp dq q0 e using r
  have := tb.isAlgebraic_field
  have top' : adjoin (adjoin k (range v)) (range ξ) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k top
  have fd := finiteDimensional_adjoin (K := adjoin k (range v)) (S := range ξ) fun x _ => Algebra.IsIntegral.isIntegral x
  rw [top'] at fd
  have := (topEquiv (F := adjoin k (range v)) (E := L)).toLinearEquiv.finiteDimensional
  exact (minpoly.natDegree_le a).trans (w361913 iso w277076 h top' (u := fun i => ⟨v i, subset_adjoin k _ ⟨i, rfl⟩⟩) dp dq q0 (fun i => (e i).symm) (.of_comp (val _) tb.1)
    ((funext e).symm ▸ tb.isAlgebraic))
theorem v044035 [Fintype σ] (c1 : 1 ≤ c) {w : Option σ → L} (r : ∀ i, ∃ p q : MvPolynomial ι k, p.totalDegree ≤ c ∧ q.totalDegree ≤ c ∧ aeval ξ q ≠ 0 ∧ aeval ξ p / aeval ξ q = w i)
    (ind : AlgebraicIndependent k (w ∘ some)) (n : ¬ AlgebraicIndependent k w) : ∃ R, RingHom.ker (aeval (R := k) w) = Ideal.span {R} ∧
      R.degreeOf none = (minpoly (adjoin k (range (w ∘ some))) (w none)).natDegree ∧ R.totalDegree ≤ (Fintype.card ι + 1) * B := by
  classical
  obtain ⟨R, z, p⟩ := (RingHom.ker_isPrime (aeval (R := k) w)).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 n)
  have w784294 : (fun o : Option σ => o.elim (w none) (w ∘ some)) = w := funext (by rintro (_ | _) <;> rfl)
  have a := v780494 (a := w none) ind p (w784294.symm ▸ z)
  rw [w784294] at a
  have al : ∀ S, range ξ ⊆ S → Algebra.IsAlgebraic (Algebra.adjoin k S) L := fun S s => isAlgebraic_adjoin_iff_top.1
    ⟨fun x => isAlgebraic_algebraMap (⟨x, adjoin.mono k _ _ s (top.ge mem_top)⟩ : adjoin k S)⟩
  have := al _ Subset.rfl
  have cd : Fintype.card σ ≤ Fintype.card ι := by simpa using ind.cardinalMk_le_trdeg.trans ((Algebra.IsAlgebraic.trdeg_le_cardinalMk k (range ξ)).trans Cardinal.mk_range_le)
  refine ⟨R, le_antisymm (fun P m => Ideal.mem_span_singleton.2 (a.1 P m)) ((Ideal.span_singleton_le_iff_mem _).2 z), a.2, Finset.sup_le fun m q =>
    (Finsupp.sum_fintype _ _ fun _ => rfl).trans_le ((Finset.sum_le_card_nsmul _ _ B fun o _ => (monomial_le_degreeOf o q).trans ?_).trans (Nat.mul_le_mul_right _ (by simpa using cd)))⟩
  refine (Nat.eq_zero_or_pos (R.degreeOf o)).elim (fun e => e.trans_le B.zero_le) fun d => ?_
  have i : AlgebraicIndependent k fun j : {j // j ≠ o} => w j := algebraicIndependent_iff.2 fun P u => by_contra fun P0 => by
    obtain ⟨Q, e⟩ := a.1 (rename Subtype.val P) ((aeval_rename _ _ _).trans u)
    have := mem_vars_iff_degreeOf_ne_zero.2 (((congrArg (degreeOf o) e).trans (degreeOf_mul_eq p.ne_zero (right_ne_zero_of_mul
      (e.symm.trans_ne ((map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).2 P0))))).trans_ne (Nat.add_pos_left d _).ne')
    obtain ⟨j, -, s⟩ := mem_vars_rename _ _ this
    exact j.2 s
  have := al ((range fun j : {j // j ≠ o} => w j) ∪ range ξ) subset_union_right
  obtain ⟨S, s1, s2, tb⟩ := exists_isTranscendenceBasis_between _ ((range fun j : {j // j ≠ o} => w j) ∪ range ξ) subset_union_left i.to_subtype_range
  have := (((finite_range _).union (finite_range ξ)).subset s2).to_subtype
  obtain ⟨f, w379032, w085608, f1⟩ : ∃ f : Option σ → Option S, f.Injective ∧ f o = none ∧ (fun x : Option S => x.elim (w o) Subtype.val) ∘ f = w :=
    ⟨Option.map (fun j => ⟨w j.1, s1 ⟨j, rfl⟩⟩) ∘ (Equiv.optionSubtypeNe o).symm, (Option.map_injective fun _ _ e => i.injective (congrArg Subtype.val e)).comp (Equiv.injective _), by simp,
      funext fun j => by by_cases e : j = o <;> simp [e, Equiv.optionSubtypeNe_symm_of_ne]⟩
  have p' := (prime_rename_iff (range f)).2 ((MulEquiv.prime_iff (renameEquiv k (Equiv.ofInjective f w379032))).2 p)
  rw [renameEquiv_apply, rename_rename] at p'
  rw [← degreeOf_rename_of_injective w379032, w085608]
  refine (v780494 tb.1 p' ((aeval_rename f _ R).trans (f1.symm ▸ z))).2.trans_le (v957260 iso w277076 h top tb (fun x => ?_) _)
  rcases s2 x.2 with ⟨j, e⟩ | ⟨j, e⟩
  exacts [e ▸ r j, ⟨X j, 1, (totalDegree_X j).trans_le c1, by simp, by simp, by simp [e]⟩]
end w258468.w186993.S
