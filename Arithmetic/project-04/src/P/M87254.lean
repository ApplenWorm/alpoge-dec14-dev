import P.M32806
import P.M52166
import P.M40362

set_option autoImplicit false
noncomputable section
namespace w803620.w449964
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Module w803620.w897272

theorem w890713 {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (c : L) {A : Set L} {B : Submodule Ω L} (h : ∀ g ∈ A, c * g ∈ B) {g : L} (m : g ∈ span Ω A) : c * g ∈ B :=
  (span_le.2 h : span Ω A ≤ B.comap (LinearMap.mulLeft Ω c)) m

section desc
open MvPolynomial
variable {F K S σ : Type} [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [IsScalarTower F K S]
theorem w707144 {V : Submodule F K} (A : MvPolynomial σ F) {P : MvPolynomial σ K} (h : ∀ α, P.coeff α ∈ V) (α : σ →₀ ℕ) : (MvPolynomial.map (algebraMap F K) A * P).coeff α ∈ V := by
  classical
  rw [coeff_mul]
  refine sum_mem fun p _ => ?_
  rw [coeff_map, ← Algebra.smul_def]
  exact V.smul_mem _ (h _)
theorem v467982 {ξ : σ → S} (w465623 : AlgebraicIndependent K ξ) {V : Set K} {f : K} (h : algebraMap K S f ∈ span (adjoin F (range ξ)) (algebraMap K S '' V)) : f ∈ span F V := by
  classical
  have key : ∀ b ∈ span (adjoin F (range ξ)) (algebraMap K S '' V), ∃ Q : MvPolynomial σ F, Q ≠ 0 ∧ ∃ P : MvPolynomial σ K, (∀ α, P.coeff α ∈ span F V) ∧ aeval ξ Q * b = aeval ξ P := by
    intro b m
    induction m using span_induction with
    | mem b m =>
      obtain ⟨v, m, rfl⟩ := m
      refine ⟨1, one_ne_zero, C v, fun α => ?_, by simp⟩
      rw [coeff_C]
      split_ifs
      exacts [subset_span m, zero_mem _]
    | zero => exact ⟨1, one_ne_zero, 0, fun _ => zero_mem _, by simp⟩
    | add b b' _ _ p q =>
      obtain ⟨Q, w828684, P, m, e⟩ := p
      obtain ⟨Q', w859488, P', m', e'⟩ := q
      refine ⟨Q * Q', mul_ne_zero w828684 w859488, MvPolynomial.map (algebraMap F K) Q' * P + MvPolynomial.map (algebraMap F K) Q * P', fun α => ?_, ?_⟩
      · exact add_mem (w707144 Q' m α) (w707144 Q m' α)
      · simp only [map_add, map_mul, aeval_map_algebraMap, ← e, ← e']
        ring
    | smul r b _ p =>
      obtain ⟨Q, w828684, P, m, e⟩ := p
      obtain ⟨A, B, w485201⟩ := (mem_adjoin_range_iff F ξ r.1).1 r.2
      have w410163 : r • b = aeval ξ A / aeval ξ B * b := by rw [← w485201]; rfl
      obtain z | z := eq_or_ne (aeval ξ B) 0
      · exact ⟨1, one_ne_zero, 0, fun _ => zero_mem _, by simp [w410163, z]⟩
      refine ⟨Q * B, mul_ne_zero w828684 fun e => z (by simp [e]), MvPolynomial.map (algebraMap F K) A * P, w707144 _ m, ?_⟩
      simp only [map_mul, aeval_map_algebraMap, ← e, w410163]
      field_simp
  obtain ⟨Q, w828684, P, m, e⟩ := key _ h
  have e' : C f * MvPolynomial.map (algebraMap F K) Q = P := w465623 (by rw [map_mul, aeval_map_algebraMap, aeval_C, mul_comm, e])
  obtain ⟨α, a0⟩ := ne_zero_iff.1 w828684
  have := m α
  rw [← e', coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def] at this
  exact (smul_mem_iff _ a0).1 this
end desc

theorem w879792 {E S κ : Type} [Field E] [Field S] [Algebra E S] [Fintype κ] {y : κ → S} (a : AlgebraicIndependent E y) : LinearIndependent E fun α : κ →₀ ℕ => ∏ i, y i ^ α i := by
  have := (MvPolynomial.basisMonomials κ E).linearIndependent.map' (MvPolynomial.aeval y).toLinearMap (LinearMap.ker_eq_bot.2 a)
  convert this using 2 with α
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]

theorem v655071 {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {y : κ → K} (a : AlgebraicIndependent F y) {g θ : K} (w586492 : g ≠ 0) (t0 : θ ≠ 0) {U V : Submodule F K}
    (fg : V.FG) (m : ∀ o : Option κ, g * o.elim 1 y ∈ U) {n : ℕ} (h : ∀ f ∈ U ^ n, θ * f ∈ V) : (n + Fintype.card κ).choose (Fintype.card κ) ≤ finrank F V := by
  classical
  have : Module.Finite F V := Module.Finite.iff_fg.2 fg
  let T := (Finset.univ : Finset (Option κ)).finsuppAntidiag n
  have w942729 : ∀ α : T, α.1 none + ∑ i, α.1 (some i) = n := fun α => by
    have := (Finset.mem_finsuppAntidiag.1 α.2).1
    rwa [Fintype.sum_option] at this
  have pm : ∀ (α : Option κ →₀ ℕ) (s : Finset (Option κ)), ∏ o ∈ s, (g * o.elim 1 y) ^ α o ∈ U ^ ∑ o ∈ s, α o := fun α s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ p =>
      rw [Finset.prod_cons, Finset.sum_cons, pow_add]
      exact Submodule.mul_mem_mul (pow_mem_pow _ (m i) _) p
  have mem : ∀ α : T, θ * g ^ n * ∏ i, y i ^ α.1.some i ∈ V := fun α => by
    have := pm α.1 Finset.univ
    rw [Fintype.sum_option, w942729] at this
    convert h _ this using 1
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.sum_option, w942729, Fintype.prod_option, Option.elim, one_pow, one_mul, mul_assoc,
      Finsupp.some_apply]
  have li := ((w879792 a).comp (fun α : T => α.1.some) fun α β e => Subtype.ext (Finsupp.ext fun o => by
    have e' : ∀ i, α.1 (some i) = β.1 (some i) := fun i => DFunLike.congr_fun e i
    cases o with
    | some i => exact e' i
    | none =>
      have p := w942729 α
      have q := w942729 β
      simp only [e'] at p
      omega)).map' (LinearMap.mulLeft F (θ * g ^ n)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (mul_ne_zero t0 (pow_ne_zero _ w586492))))
  have w341340 : LinearIndependent F fun α : T => (⟨_, mem α⟩ : V) := .of_comp V.subtype li
  have c := w341340.fintype_card_le_finrank
  rw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_option] at c
  rwa [← Nat.choose_symm_add, show n + Fintype.card κ = Fintype.card κ + 1 + n - 1 by omega]

theorem up {L S Ω E ι : Type} [Field L] [Field S] [Field Ω] [Field E] {O : ValuationSubring L} {φ : O →+* S} [Algebra Ω L] [Algebra E S] [Fintype ι]
    (hK : ∀ c b, (algebraMap Ω L c, b) ∈ w779923 φ → b ∈ range (algebraMap E S)) {r : ι → L} {r' : ι → S} (h : ∀ i, (r i, r' i) ∈ w779923 φ) (a : AlgebraicIndependent E r') :
    AlgebraicIndependent Ω r := by
  refine algebraicIndependent_iff.2 fun P e => ?_
  have li := v957874 hK (g := fun α : P.support => ∏ i, r i ^ α.1 i) (fun α => by
    have := prod_mem fun i (_ : i ∈ Finset.univ) => pow_mem (h i) (α.1 i)
    convert this using 1
    ext
    · simp [Prod.fst_prod]
    · simp [Prod.snd_prod]) ((w879792 a).comp (fun α : P.support => α.1) Subtype.val_injective)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← Finset.sum_coe_sort] at e
  have z := Fintype.linearIndependent_iff.1 li (fun α => P.coeff α.1) (by simpa only [Algebra.smul_def] using e)
  ext α
  by_contra n
  exact n (z ⟨α, MvPolynomial.mem_support_iff.2 n⟩)

theorem w917691 {k K Ω L σ τ : Type} [Field k] [Field K] [Field Ω] [Field L] [Algebra k K] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] [Fintype σ] [Fintype τ]
    (j : K →ₐ[k] L) (A : Set K) {z : σ → K} (tb : IsTranscendenceBasis k z) {r : τ → L} (a : AlgebraicIndependent Ω r) (m : ∀ i, r i ∈ adjoin Ω (j '' A))
    (c : Fintype.card σ ≤ Fintype.card τ) : Algebra.IsAlgebraic (adjoin k A) K := by
  set E := adjoin k A
  set M := adjoin Ω (j '' A)
  have h : ∀ e : E, j e ∈ M := fun e => (adjoin_le_iff.2 fun x p => subset_adjoin Ω _ ⟨x, p, rfl⟩ : E ≤ (M.restrictScalars k).comap j) e.2
  let j' : E →ₐ[k] M :=
    { toFun := fun e => ⟨j e, h e⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp)
      commutes' := fun c => Subtype.ext (j.commutes c) }
  have top : adjoin Ω (range j') = ⊤ := lift_injective _ (by
    rw [lift_adjoin, lift_top]
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · rintro _ ⟨x, p, rfl⟩
      exact ⟨_, ⟨⟨x, subset_adjoin k _ p⟩, rfl⟩, rfl⟩)
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' k E
  have := w897264.v784864 j' hb top
  have l1 : Algebra.trdeg Ω M ≤ Algebra.trdeg k E :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω (range (j' ∘ b))).trans (Cardinal.mk_range_le.trans hb.cardinalMk_eq_trdeg.le)
  have a' : AlgebraicIndependent Ω fun i => (⟨r i, m i⟩ : M) := .of_comp M.val a
  have w079641 : (Fintype.card σ : Cardinal) ≤ Algebra.trdeg k E := ((Nat.cast_le.2 c).trans (Cardinal.mk_fintype τ).ge).trans (a'.cardinalMk_le_trdeg.trans l1)
  have e := trdeg_add_eq k E (A := K)
  rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at e
  refine trdeg_eq_zero_iff.1 (le_zero_iff.1 ((Cardinal.add_nat_le_add_nat_iff (Fintype.card σ)).1 ?_))
  rw [zero_add, add_comm]
  exact (add_le_add w079641 le_rfl).trans e.le

theorem v455516 {k K Ω L : Type} [Field k] [Field K] [Field Ω] [Field L] [Algebra k K] [Algebra Ω L] [Algebra k L] (j : K →ₐ[k] L) {U : Submodule k K} (n : U ≠ ⊥) {G G' : L}
    (h : G ∈ span Ω (j '' U)) (h' : G' ∈ span Ω (j '' U)) : G * G'⁻¹ ∈ adjoin Ω (j '' {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}) := by
  obtain ⟨g, m, w586492⟩ := U.exists_mem_ne_zero_of_ne_bot n
  have q : ∀ G ∈ span Ω (j '' U), (j g)⁻¹ * G ∈ adjoin Ω (j '' {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}) := fun G p =>
    w890713 (B := (adjoin Ω (j '' {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'})).toSubalgebra.toSubmodule) _ (by
      rintro _ ⟨u, mu, rfl⟩
      exact subset_adjoin Ω _ ⟨_, ⟨u, mu, g, m, rfl⟩, by rw [map_div₀, div_eq_inv_mul]⟩) p
  have := div_mem (q _ h) (q _ h')
  rwa [mul_div_mul_left _ _ (inv_ne_zero ((map_ne_zero j).2 w586492)), div_eq_mul_inv] at this

section frames
variable {k K Ω L σ ι : Type} [Field k] [Field K] [Field Ω] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]
theorem w602523 {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ w392597 D m ↔ w161820 D m (fun _ => 1) g := w106561
theorem v798554 [Fintype ι] {D : σ → Derivation k K K} {m : ℕ} {g : K} {x : ι → K} : w161820 D m (fun O => (ht x O)⁻¹) g ↔ ∀ o : Option ι, g * o.elim 1 x ∈ w392597 D m := by
  refine ⟨fun h o => w602523.2 fun O d => ?_, fun h O d => ?_⟩
  · rw [mul_comm]
    refine (h O d).smul (mul_inv_le_one_of_le₀ ?_ zero_le)
    cases o with
    | none => simpa using w017923 x O
    | some i => exact w647261 x O i
  · obtain ⟨β, w142726, w564077, v⟩ := w549013 x O
    obtain ⟨o, rfl⟩ : ∃ o : Option ι, o.elim 1 x = β := by
      rcases w142726 with rfl | ⟨i, rfl⟩
      exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    have := (w602523.1 (h o) O d).smul (g' := (o.elim 1 x)⁻¹) (γ' := (ht x O)⁻¹) (by rw [map_inv₀, v, mul_one])
    rwa [mul_comm, mul_inv_cancel_right₀ w564077] at this
theorem v407508 [Fintype ι] {D : σ → Derivation k K K} {m w c : ℕ} {g G : K} {x : ι → K} (h : w161820 D m (fun O => (ht x O)⁻¹) g) (h' : w161820 D w (fun O => ht x O ^ c) G) :
    g ^ c * G ∈ w392597 D (w + c * m) := w602523.2 fun O d => by
  have := (h' O d).mul ((h O d).pow c)
  rwa [← mul_pow, mul_inv_cancel₀ (w414510 x O).ne', one_pow, mul_comm G] at this
theorem v563462 (D : σ → Derivation k K K) {c : σ → k} (c0 : ∀ i, c i ≠ 0) (m : ℕ) : w392597 (fun a => algebraMap k K (c a) • D a) m = w392597 D m := by
  have e : ∀ O, w927134 k O → ∀ u, O.valuation (w707046 (fun a => algebraMap k K (c a) • D a) u) = O.valuation (w707046 D u) := fun O d u => by
    have : w707046 (fun a => algebraMap k K (c a) • D a) u = (∏ a, algebraMap k K (c a)) * w707046 D u := Matrix.det_mul_column _ _
    have v : ∀ a, O.valuation (algebraMap k K (c a)) = 1 := fun a => (O.valuation_eq_one_iff ⟨_, d.2 _⟩).1
      (IsUnit.of_mul_eq_one ⟨_, d.2 (c a)⁻¹⟩ (Subtype.ext (by simp [c0 a])))
    rw [this, map_mul, map_prod, Finset.prod_eq_one fun a _ => v a, one_mul]
  ext g
  simp only [w602523, w161820, w588642]
  exact forall₂_congr fun O d => by simp only [e O d]
theorem rel (w790521 : w992987) [CharZero k] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] {j : K →ₐ[k] L} (ge : v775441 k K) (fr : v810589 Ω j) {z : σ → K}
    {D : σ → Derivation k K K} (f : w387038 z D) {Y : σ → L} {D' : σ → Derivation Ω L L} (f' : w387038 Y D') (h : ∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, Y i = c • j (z i) + algebraMap Ω L c') (m : ℕ) :
    w392597 D' m = span Ω (j '' w392597 D m) := by
  choose c c0 c' e using h
  rw [← v563462 D' c0]
  refine w790521 k Ω L K j ge fr σ z D _ m f ⟨f'.fg, (w897264.w774972 j f.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (w897264.v784864 j f.tb fr.1), fun a b => ?_⟩
  have := f'.dual a b
  rw [e, map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, Algebra.smul_def] at this
  rw [Derivation.smul_apply, smul_eq_mul, Function.comp_apply]
  split_ifs at this ⊢ with q
  · rwa [q] at this ⊢
  · rw [(mul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 (c0 b)), mul_zero]
theorem w410939 (w102785 : w866873) [CharZero k] (fg : v021549 k K) [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {u : Option ι → K} {Y : σ → K} (w553883 : w220459 k O (Sum.elim u Y) (.inl none))
    [Algebra k L] {φ : O →+* L} (w592866 : Function.Surjective φ) (lo : IsLocalHom φ) (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k L c) {s : ι → L} {Y' : σ → L}
    (hs : ∀ i, ∃ h, φ ⟨u (some i), h⟩ = s i) (hY : ∀ i, ∃ h, φ ⟨Y i, h⟩ = Y' i) : v021549 k L ∧ IsTranscendenceBasis k (Sum.elim s Y') := by
  obtain ⟨a, b⟩ := (w102785 k K fg _ O _ _ w553883).2.2.2.2.2 L φ (fun i => Sum.elim (fun o : Option ι => o.elim 0 s) Y' i.1) w592866 lo hc (by
    rintro ⟨(_ | i) | i, n⟩
    exacts [absurd rfl n, hs i, hY i])
  let e : ι ⊕ σ ≃ {i : Option ι ⊕ σ // i ≠ .inl none} := .ofBijective (fun b => ⟨b.map some id, by cases b <;> simp⟩) ⟨fun a b e => by
    have := congrArg Subtype.val e
    cases a <;> cases b <;> simp_all, by
    rintro ⟨(_ | i) | i, n⟩
    exacts [absurd rfl n, ⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]⟩
  refine ⟨a, ?_⟩
  convert (isTranscendenceBasis_equiv e).2 b using 1
  ext i
  cases i <;> rfl
end frames

end w803620.w449964
