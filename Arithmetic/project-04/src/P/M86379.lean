import P.M74454
set_option autoImplicit false

namespace w740347.w821864.w138145
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter IntermediateField Module
noncomputable section
variable {k K K' ι σ : Type} [Field k] [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}

theorem v072991 [Algebra K K'] [w878349 W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (w452652 W) (w398963 W' ∘ b)) {a : K'} (h : a ∈ W') :
    (∀ i, b.repr a i ∈ W) ∧ w398963 W' a = ∑ i, w398963 W (b.repr a i) • w398963 W' (b i) := by
  have c := v724479 b li Finset.univ (b.repr a) (by rwa [b.sum_repr])
  exact ⟨fun i => c i (Finset.mem_univ i), by rw [← w602517 b li _ _ c, b.sum_repr]⟩
theorem v159054 [Algebra K K'] [w878349 W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (w452652 W) (w398963 W' ∘ b)) :
    finrank (w452652 W) (w452652 W') = finrank K K' ∧ ∀ a ∈ W', Algebra.trace K K' a ∈ W ∧
      Algebra.trace (w452652 W) _ (w398963 W' a) = w398963 W (Algebra.trace K K' a) := by
  classical
  let b' : Basis ι (w452652 W) (w452652 W') := Basis.mk li fun x _ => by
    obtain ⟨a, h, rfl⟩ := w806458 x
    rw [(v072991 b li h).2]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have e : ∀ i, b' i = w398963 W' (b i) := fun i => Basis.mk_apply _ _ i
  have r : ∀ a ∈ W', ∀ i, b'.repr (w398963 W' a) i = w398963 W (b.repr a i) := fun a h i => by
    rw [(v072991 b li h).2]
    simp only [← e]
    rw [b'.repr_sum_self]
  refine ⟨by rw [finrank_eq_card_basis b, finrank_eq_card_basis b'], fun a h => ?_⟩
  have m := fun i => mul_mem h (w484500 b li i)
  simp only [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  refine ⟨sum_mem fun i _ => (v072991 b li (m i)).1 i, ?_⟩
  rw [w463196 _ _ fun i _ => (v072991 b li (m i)).1 i]
  exact Finset.sum_congr rfl fun i _ => by rw [e, ← w485818 h (w484500 b li i), r _ (m i)]

theorem v761929 [Algebra k K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K)
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (V : ValuationSubring k) [w878349 V W] (U : ValuationSubring (adjoin k (Set.range z)))
    [w878349 U W] {n : ℕ} (b : Basis (Fin n) (adjoin k (Set.range z)) K) (li : LinearIndependent (w452652 U) (w398963 W ∘ b))
    (w465623 : AlgebraicIndependent (w452652 V) (w398963 W ∘ z)) (hD : ∀ i j, D i (b j) ∈ W) (hn : w398963 W (n.factorial : ℕ) ≠ 0) :
    ∃ D', w196953 (k := w452652 V) (w398963 W ∘ z) D' ∧ ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (w398963 W a) = w398963 W (D i a) := by
  have lb : ∀ i (x y : K), D i (x * y) = x * D i y + y * D i x := fun i x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let S : Subsemiring K :=
    { carrier := {a | a ∈ W ∧ (∀ i, D i a ∈ W) ∧ w398963 W a ∈ adjoin (w452652 V) (Set.range (w398963 W ∘ z))}
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun i => by rw [lb]; exact add_mem (mul_mem x.1 (y.2.1 i)) (mul_mem y.1 (x.2.1 i)),
        by rw [w485818 x.1 y.1]; exact mul_mem x.2.2 y.2.2⟩
      one_mem' := ⟨one_mem W, fun i => by rw [Derivation.map_one_eq_zero]; exact zero_mem W, by rw [w499298]; exact one_mem _⟩
      add_mem' := fun x y => ⟨add_mem x.1 y.1, fun i => by rw [map_add]; exact add_mem (x.2.1 i) (y.2.1 i),
        by rw [w571952 x.1 y.1]; exact add_mem x.2.2 y.2.2⟩
      zero_mem' := ⟨zero_mem W, fun i => by rw [map_zero]; exact zero_mem W, by rw [w360410]; exact zero_mem _⟩ }
  have w085161 : ∀ j, z j ∈ W := fun j => w527494 (w465623.linearIndependent.ne_zero j)
  have w998085 : ∀ j, z j ∈ S := fun j => ⟨w085161 j, fun i => by rw [du]; split_ifs; exacts [one_mem W, zero_mem W], subset_adjoin _ _ ⟨j, rfl⟩⟩
  have cS : ∀ q ∈ V, algebraMap k K q ∈ S := fun q h => ⟨w885977.2 h, fun i => by rw [Derivation.map_algebraMap]; exact zero_mem W,
    by rw [← w315637 (W := V)]; exact IntermediateField.algebraMap_mem _ _⟩
  have w609057 : ∀ u ∈ S, w398963 W u ≠ 0 → u⁻¹ ∈ S := fun u h r => ⟨w243251 r, fun i => by
    rw [Derivation.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (w243251 r) 2)) (h.2.1 i), by rw [w772333 r]; exact inv_mem h.2.2⟩
  have lm : LinearIndependent (w452652 V) (w398963 W ∘ fun m : σ →₀ ℕ => ∏ j, z j ^ m j) := by
    have := (MvPolynomial.basisMonomials σ (w452652 V)).linearIndependent.map' (MvPolynomial.aeval (w398963 W ∘ z)).toLinearMap
      (LinearMap.ker_eq_bot.2 w465623)
    convert this using 1
    funext m
    rw [Function.comp_apply, w364730 _ _ fun j _ => pow_mem (w085161 j) _]
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, w606341 (w085161 _)]
  have w613781 : ∀ P : MvPolynomial σ k, ∃ q : k, ∃ u ∈ S, w398963 W u ≠ 0 ∧ MvPolynomial.aeval z P = algebraMap k K q * u := fun P => by
    obtain ⟨q, c, h, e, u⟩ := v418731 _ lm P.support fun m => P.coeff m
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [Algebra.smul_def] at e u
    rcases u with rfl | u
    · exact ⟨0, 1, one_mem S, by rw [w499298]; exact one_ne_zero, by rw [e, map_zero, zero_mul, zero_mul]⟩
    · exact ⟨q, _, sum_mem fun m x => mul_mem (cS _ (h m x).1) (prod_mem fun j _ => pow_mem (w998085 j) _), u, e⟩
  have fr : ∀ c : adjoin k (Set.range z), ∃ q : k, ∃ u ∈ S, w398963 W u ≠ 0 ∧ algebraMap _ K c = algebraMap k K q * u := fun c => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k z c.1).1 c.2
    obtain ⟨q, u, h, r, x⟩ := w613781 P
    obtain ⟨q', u', h', r', x'⟩ := w613781 Q
    refine ⟨q / q', u * u'⁻¹, mul_mem h (w609057 _ h' r'), ?_, e.trans ?_⟩
    · rw [w485818 h.1 (w243251 r'), w772333 r']; exact mul_ne_zero r (inv_ne_zero r')
    · rw [x, x', map_div₀, mul_div_mul_comm, div_eq_mul_inv u]
  have w427920 : ∀ c ∈ U, algebraMap _ K c ∈ S := fun c h => by
    obtain ⟨q, u, m, r, e⟩ := fr c
    have := mul_mem ((w885977 (W' := W)).2 h) (w243251 r)
    rw [e, mul_inv_cancel_right₀ (w267163 r)] at this
    rw [e]
    exact mul_mem (cS q (w885977.1 this)) m
  have w374330 : ∀ i, ∀ a ∈ W, D i a ∈ W := fun i a h => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun j _ => ?_
    have := w427920 _ ((v072991 b li h).1 j)
    rw [Algebra.smul_def, lb]
    exact add_mem (mul_mem this.1 (hD i j)) (mul_mem (w484500 b li j) (this.2.1 i))
  have lc : ∀ i (q : k) (x : K), D i (algebraMap k K q * x) = algebraMap k K q * D i x := fun i q x => by
    rw [lb, Derivation.map_algebraMap, mul_zero, add_zero]
  have w942729 : ∀ i, ∀ a ∈ W, w398963 W a = 0 → w398963 W (D i a) = 0 := fun i a h r => by
    obtain ⟨c, c', -, e, u⟩ := v418731 b li Finset.univ (b.repr a)
    rw [b.sum_repr] at e
    rcases u with rfl | u
    · rw [e, map_zero, zero_mul, map_zero, w360410]
    obtain ⟨q, u', m, r', e'⟩ := fr c
    rw [e', mul_assoc] at e
    rw [w603985 h, e, map_mul, map_mul, w271877 u, w271877 r', mul_one, mul_one] at r
    rw [w603985 (w374330 i a h), e, lc, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (w374330 i _ (mul_mem m.1 (w527494 u))))).trans_lt r
  have ex : ∀ i, ∃ D' : Derivation (w452652 V) (w452652 W) (w452652 W), ∀ a ∈ W, D' (w398963 W a) = w398963 W (D i a) := fun i => by
    obtain ⟨T, t⟩ := v467982 (W := W) (W' := W) (D i).toLinearMap.toAddMonoidHom (w374330 i) (w942729 i)
    replace t : ∀ a ∈ W, T (w398963 W a) = w398963 W (D i a) := t
    have t1 : ∀ (c : w452652 V) x, T (c • x) = c • T x := fun c x => by
      obtain ⟨c, hc, rfl⟩ := w806458 c
      obtain ⟨x, hx, rfl⟩ := w806458 x
      rw [← w894245 hc hx, t _ (smul_mem' hc hx), t _ hx, ← w894245 hc (w374330 i x hx), Derivation.map_smul]
    have t2 : ∀ x y, T (x * y) = x • T y + y • T x := fun x y => by
      obtain ⟨x, hx, rfl⟩ := w806458 x
      obtain ⟨y, hy, rfl⟩ := w806458 y
      rw [← w485818 hx hy, t _ (mul_mem hx hy), t _ hx, t _ hy, lb, w571952 (mul_mem hx (w374330 i y hy)) (mul_mem hy (w374330 i x hx)),
        w485818 hx (w374330 i y hy), w485818 hy (w374330 i x hx), smul_eq_mul, smul_eq_mul]
    exact ⟨Derivation.mk' ⟨⟨T, map_add T⟩, t1⟩ t2, t⟩
  choose D' d using ex
  have sp : Submodule.span (adjoin (w452652 V) (Set.range (w398963 W ∘ z))) (Set.range (w398963 W ∘ b)) = ⊤ := top_unique fun x _ => by
    obtain ⟨a, h, rfl⟩ := w806458 x
    rw [(v072991 b li h).2]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, w315637]
    exact Submodule.smul_mem _ (⟨_, (w427920 _ ((v072991 b li h).1 j)).2.2⟩ : adjoin (w452652 V) (Set.range (w398963 W ∘ z)))
      (Submodule.subset_span ⟨j, rfl⟩)
  have fd : FiniteDimensional (adjoin (w452652 V) (Set.range (w398963 W ∘ z))) (w452652 W) :=
    ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, sp⟩⟩
  refine ⟨D', ⟨fun i j => ?_, w465623, fd, by_contra fun x => hn ?_⟩, fun i a h => ⟨w374330 i a h, d i a h⟩⟩
  · rw [Function.comp_apply, d i _ (w085161 j), du]
    split_ifs
    exacts [w499298, w360410]
  · have e := Algebra.trace_algebraMap (S := w452652 W) (1 : adjoin (w452652 V) (Set.range (w398963 W ∘ z)))
    rw [Algebra.trace_eq_zero_of_not_isSeparable x, LinearMap.zero_apply, nsmul_one] at e
    have e' := congrArg (algebraMap _ (w452652 W)) e
    rw [map_zero, map_natCast] at e'
    obtain ⟨j, y⟩ := Nat.dvd_factorial finrank_pos ((finrank_le_of_span_eq_top sp).trans_eq (Fintype.card_fin n))
    rw [w771547, y, Nat.cast_mul, ← e', zero_mul]

theorem w716448 [Algebra 𝕜 K] [w682062 𝕜 K] [Finite σ] (z : σ → K) : w682062 𝕜 (adjoin 𝕜 (Set.range z)) where
  toCharZero := charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  reg a x := by
    obtain ⟨q, e⟩ := mem_bot.1 (w682062.reg _ (x.algHom (adjoin 𝕜 (Set.range z)).val))
    exact mem_bot.2 ⟨q, Subtype.ext e⟩
  fg := by
    suffices h : adjoin 𝕜 (Set.range fun j => (⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin 𝕜 (Set.range z))) = ⊤ from
      h ▸ fg_adjoin_of_finite (Set.finite_range _)
    refine top_unique ?_
    rintro ⟨a, h⟩ -
    induction h using adjoin_induction with
    | mem x m => obtain ⟨j, rfl⟩ := m; exact subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap q => exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy

end
end w740347.w821864.w138145
namespace w740347.w821864
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open w138145 Filter IntermediateField
theorem w595857 : w972588 𝕜 := fun W r K K' _ _ _ _ _ _ _ _ => by
  refine ⟨fun _ => (r.ind K K' _ _ (Module.finBasis K K').linearIndependent).mono fun p h _ => v159054 _ h, fun σ _ _ z D f => ?_⟩
  haveI := w716448 (𝕜 := 𝕜) z
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  haveI := f.fin
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K
  filter_upwards [r.ind _ K _ _ b.linearIndependent, r.w500014 K σ z f.ind, r.map _ K (IsScalarTower.toAlgHom 𝕜 (adjoin 𝕜 (Set.range z)) K),
    eventually_all.2 fun i => eventually_all.2 fun j => r.mem K (D i (b j)),
    w916055 (K := K) r (Nat.cast_ne_zero.2 (Module.finrank (adjoin 𝕜 (Set.range z)) K).factorial_ne_zero)] with p h1 h2 h3 h4 h5 _
  obtain ⟨β, e⟩ := w589670 (algebraMap (adjoin 𝕜 (Set.range z)) K) h3
  letI : w878349 (W _ p) (W K p) := ⟨β, e⟩
  exact v761929 z D f.dual _ _ b h1 h2 h4 h5
end w740347.w821864
