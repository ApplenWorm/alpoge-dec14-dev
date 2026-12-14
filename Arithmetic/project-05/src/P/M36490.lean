module
public import P.M88261
public import P.M37218

@[expose] public section

noncomputable section
namespace w387988.w430892.w316152
open MvPolynomial

theorem w812962 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (F : IntermediateField k K) (S : Finset (K →ₐ[k] L)) (h : ∀ σ ∈ S, ∀ τ ∈ S, ∀ x ∈ F, σ x = τ x) :
    (S.card : Cardinal) ≤ Module.rank F K := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨σ₀, w645331⟩
  · simp
  letI : Algebra F L := (σ₀.toRingHom.comp (algebraMap F K)).toAlgebra
  let e : S → (K →ₐ[F] L) := fun σ =>
    { (σ.1 : K →ₐ[k] L).toRingHom with
      commutes' := fun x => by
        change σ.1 (algebraMap F K x) = σ₀ (algebraMap F K x)
        exact h σ.1 σ.2 σ₀ w645331 _ (by rw [IntermediateField.algebraMap_apply]; exact x.2) }
  have he : Function.Injective e := fun σ τ hστ =>
    Subtype.ext (AlgHom.ext fun x => DFunLike.congr_fun hστ x)
  by_cases hfin : Module.Finite F K
  · calc (S.card : Cardinal) = Cardinal.mk S := (Cardinal.mk_coe_finset).symm
      _ ≤ Cardinal.mk (K →ₐ[F] L) := Cardinal.mk_le_of_injective he
      _ ≤ Cardinal.lift (Module.rank F K) := cardinalMk_algHom_le_rank F K L
      _ = Module.rank F K := Cardinal.lift_id _
  · have : Cardinal.aleph0 ≤ Module.rank F K := not_lt.1 fun h' => hfin (Module.rank_lt_aleph0_iff.1 h')
    exact Cardinal.natCast_lt_aleph0.le.trans this

section Embedding

variable {κ : Type} [Field κ] {σ : Type} (P : Ideal (MvPolynomial σ κ)) [P.IsPrime]

private def gen (l : σ) : FractionRing (MvPolynomial σ κ ⧸ P) :=
  algebraMap (MvPolynomial σ κ ⧸ P) _ (Ideal.Quotient.mk P (X l))

private theorem w347076 (Q : MvPolynomial σ κ) :
    aeval (gen P) Q =
      algebraMap (MvPolynomial σ κ ⧸ P) (FractionRing (MvPolynomial σ κ ⧸ P)) (Ideal.Quotient.mk P Q) := by
  have : (aeval (gen P) : MvPolynomial σ κ →ₐ[κ] _) =
      (IsScalarTower.toAlgHom κ (MvPolynomial σ κ ⧸ P) (FractionRing (MvPolynomial σ κ ⧸ P))).comp
        (Ideal.Quotient.mkₐ κ P) :=
    MvPolynomial.algHom_ext fun l => by simp [gen]
  exact DFunLike.congr_fun this Q

private theorem w520014 : IntermediateField.adjoin κ (Set.range (gen P)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hmem : ∀ w : MvPolynomial σ κ ⧸ P,
      algebraMap _ (FractionRing (MvPolynomial σ κ ⧸ P)) w ∈ IntermediateField.adjoin κ (Set.range (gen P)) := by
    intro w
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← w347076]
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (IntermediateField.subset_adjoin κ _ ⟨l, rfl⟩)
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ κ ⧸ P) z
  exact div_mem (hmem x) (hmem y)

private theorem w429498 :
    Algebra.trdeg κ (FractionRing (MvPolynomial σ κ ⧸ P)) = Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  haveI : FaithfulSMul κ (MvPolynomial σ κ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap κ _).injective
  haveI : FaithfulSMul (MvPolynomial σ κ ⧸ P) (FractionRing (MvPolynomial σ κ ⧸ P)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective _ _)
  haveI : Algebra.IsAlgebraic (MvPolynomial σ κ ⧸ P) (FractionRing (MvPolynomial σ κ ⧸ P)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  rw [← trdeg_add_eq κ (MvPolynomial σ κ ⧸ P) (A := FractionRing (MvPolynomial σ κ ⧸ P)),
    trdeg_eq_zero_iff.2 this, add_zero]

private theorem w505266 {L : Type} [Field L] [Algebra κ L] (ξ : σ → L)
    (w441061 : RingHom.ker (aeval ξ) = P) :
    ∃ e : FractionRing (MvPolynomial σ κ ⧸ P) →ₐ[κ] L, ∀ Q : MvPolynomial σ κ, e (aeval (gen P) Q) = aeval ξ Q := by
  have hle : ∀ a ∈ P, aeval ξ a = 0 := fun a ha => by rw [← RingHom.mem_ker, w441061]; exact ha
  let g := Ideal.Quotient.liftₐ P (aeval ξ) hle
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [Ideal.Quotient.eq_zero_iff_mem, ← w441061, RingHom.mem_ker]
    exact hw
  refine ⟨IsFractionRing.liftAlgHom hg, fun Q => ?_⟩
  rw [w347076, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

private theorem w315648 {L : Type} [Field L] [Algebra κ L] {d : ℕ}
    (e : FractionRing (MvPolynomial σ κ ⧸ P) →ₐ[κ] L) (ξ : σ → L) (he : ∀ Q : MvPolynomial σ κ, e (aeval (gen P) Q) = aeval ξ Q)
    (f : Option (Fin d) → MvPolynomial σ κ) (η : Fin d → L) (hη : AlgebraicIndependent κ η)
    (hsome : ∀ k, aeval ξ (f (some k)) / aeval ξ (f none) = η k) :
    AlgebraicIndependent κ fun k => aeval (gen P) (f (some k)) / aeval (gen P) (f none) :=
  by
  refine AlgebraicIndependent.of_comp e ?_
  convert hη using 1
  funext k
  simp [map_div₀, he, hsome]

private theorem w343382 {L : Type} [Field L] [Algebra κ L] {d : ℕ} (ξ : σ → L)
    (w441061 : RingHom.ker (aeval ξ) = P) (f : Option (Fin d) → MvPolynomial σ κ) (η : Fin d → L)
    (hη : AlgebraicIndependent κ η) (hsome : ∀ k, aeval ξ (f (some k)) / aeval ξ (f none) = η k) :
    (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  obtain ⟨e, he⟩ := w505266 P ξ w441061
  have := (w315648 P e ξ he f η hη hsome).cardinalMk_le_trdeg
  rwa [Cardinal.mk_fin, w429498] at this

end Embedding

private def w302460 {κ σ : Type} [Field κ] (d : ℕ) (P : Ideal (MvPolynomial σ κ)) (w686899 : ℕ) : Prop :=
  ∀ (D : ℕ) (f : Option (Fin d) → MvPolynomial σ κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
    ∀ (L : Type) [Field L] [Algebra κ L] (η : Fin d → L), AlgebraicIndependent κ η →
    ∀ {ι : Type} (T : Finset ι) (ξ : ι → σ → L), Set.InjOn ξ T → (∀ t ∈ T, RingHom.ker (aeval (ξ t)) = P) →
      (∀ t ∈ T, aeval (ξ t) (f none) ≠ 0) →
      (∀ t ∈ T, ∀ k, aeval (ξ t) (f (some k)) / aeval (ξ t) (f none) = η k) → T.card ≤ w686899 * D ^ d

private theorem w552369 (w795580 : w603568) {κ σ : Type} [Field κ] [Finite σ] {d : ℕ}
    (P : Ideal (MvPolynomial σ κ)) [P.IsPrime] (h : Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) = d) :
    ∃ w686899, w302460 d P w686899 := by
  obtain ⟨w686899, w222260⟩ := w795580 κ (FractionRing (MvPolynomial σ κ ⧸ P)) σ (gen P) (w520014 P) d
    (by rw [w429498, h])
  refine ⟨w686899, fun D f hD hf L _ _ η hη ι T ξ hinj w441061 hnone hsome => ?_⟩
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  have he : ∀ t ∈ T, ∃ e : FractionRing (MvPolynomial σ κ ⧸ P) →ₐ[κ] L,
      ∀ Q : MvPolynomial σ κ, e (aeval (gen P) Q) = aeval (ξ t) Q := fun t ht => w505266 P (ξ t) (w441061 t ht)
  haveI : Nonempty (FractionRing (MvPolynomial σ κ ⧸ P) →ₐ[κ] L) := ⟨(he t₀ ht₀).choose⟩
  choose! e he using he
  have hrank := w222260 D f hD hf (w315648 P (e t₀) (ξ t₀) (he t₀ ht₀) f η hη (hsome t₀ ht₀))
  have w376249 : Set.InjOn e T := fun t ht t' ht' htt' => hinj ht ht' (funext fun l => by
    have h1 := he t ht (X l)
    have h2 := he t' ht' (X l)
    simp only [aeval_X] at h1 h2
    rw [← h1, ← h2, htt'])
  have hcard := w812962
    (IntermediateField.adjoin κ (Set.range fun i => aeval (gen P) (f (some i)) / aeval (gen P) (f none)))
    (T.image e) ?_
  · rw [Finset.card_image_of_injOn w376249] at hcard
    exact_mod_cast hcard.trans hrank
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      simp [map_div₀, he t ht, he t' ht', hsome t ht, hsome t' ht']
    | algebraMap x => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | inv x _ hx => simp [hx]
    | mul x y _ _ hx hy => simp [hx, hy]

private noncomputable instance w930230 {κ W : Type} [Field κ] (U : Ultrafilter W) :
    Algebra κ ((U : Filter W).Germ κ) :=
  ((Filter.Germ.coeRingHom (U : Filter W)).comp (Pi.constRingHom W κ)).toAlgebra

private theorem w256977 {κ W σ : Type} [Field κ] (U : Ultrafilter W) (z : W → σ → κ) (Q : MvPolynomial σ κ) :
    aeval (fun l => ((fun a => z a l : W → κ) : (U : Filter W).Germ κ)) Q =
      ((fun a => eval (z a) Q : W → κ) : (U : Filter W).Germ κ) := by
  induction Q using MvPolynomial.induction_on with
  | C x => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p l hp => simp only [map_mul, aeval_X, hp, eval_X]; rfl

private theorem w247577 {κ W : Type} [Field κ] {U : Ultrafilter W} {f : W → κ} :
    ((f : (U : Filter W).Germ κ) ≠ 0) ↔ ∀ᶠ a in (U : Filter W), f a ≠ 0 := by
  rw [Ne, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq, Ultrafilter.eventually_not]
  rfl

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : w725540 law V)

theorem w558616 (w795580 : w603568) (A : Set V) :
    ∃ C : ℕ, ∀ (D : ℕ) (α : V →+ V), 0 < D → w550705 c α D → dim c A ≤ dim c (α '' A) →
      ∀ Θ : Finset V, (∀ t ∈ Θ, t ∈ A ∧ α t = 0) → (∀ a ∈ A, ∀ t ∈ Θ, a + t ∈ A) →
        Θ.card ≤ C * D ^ dim c A := by
  classical
  set d := dim c A
  set w206550 : Set (Fin (r + 1) × Ideal (MvPolynomial (Fin (r + 1)) κ)) :=
    {p | p.2.IsPrime ∧ w140899 c A p.1 ≤ p.2 ∧
      (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ p.2)}
  have hfin : w206550.Finite := by
    refine (Set.finite_iUnion fun o => (w312793 c A o).image fun P => (o, P)).subset ?_
    rintro ⟨o, P⟩ hp
    exact Set.mem_iUnion.2 ⟨o, P, hp, rfl⟩
  have hbound : ∀ P : Ideal (MvPolynomial (Fin (r + 1)) κ), ∃ w686899 : ℕ,
      P.IsPrime → Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) = d → w302460 d P w686899 := by
    intro P
    by_cases hP : P.IsPrime
    · by_cases h : Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) = d
      · obtain ⟨w686899, w222260⟩ := w552369 w795580 P h
        exact ⟨w686899, fun _ _ => w222260⟩
      · exact ⟨0, fun _ h' => absurd h' h⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose CP w095606 using hbound
  refine ⟨∑ p ∈ hfin.toFinset, CP p.2, fun D α hD hα hdim Θ hΘ hA => ?_⟩
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  obtain ⟨N, g, w192123, w631707, w299092⟩ := hα
  obtain ⟨o, i₀, hi₀⟩ := w037398 (c := c) (A := α '' A) ⟨α t₀, t₀, (hΘ t₀ ht₀).1, rfl⟩
  set i : Fin d → Fin (r + 1) := i₀ ∘ Fin.castLE hdim
  have hi : w426445 c (α '' A) o i := by
    intro Q hQ
    apply rename_injective _ (Fin.castLE_injective hdim)
    rw [map_zero]
    apply hi₀
    intro v w573381 x hx hxo
    rw [eval_rename]
    exact hQ v w573381 x hx hxo
  have huniq : ∀ {v : V} {y y' : Fin (r + 1) → κ}, c.Has v y → c.Has v y' → y o = 1 → y' o = 1 → y' = y := by
    intro v y y' hy hy' h h'
    obtain ⟨u, -, rfl⟩ := (c.w539326 hy).1 hy'
    simp only [Pi.smul_apply, smul_eq_mul, h, mul_one] at h'
    rw [h', one_smul]
  let B : MvPolynomial (Fin d) κ → Set V := fun Q =>
    {a | a ∈ A ∧ ∃ y, c.Has (α a) y ∧ y o = 1 ∧ eval (y ∘ i) Q ≠ 0}
  have w068587 : ∀ Q, Q ≠ 0 → (B Q).Nonempty := by
    intro Q hQ
    by_contra w713276
    refine hQ (hi Q ?_)
    rintro _ ⟨a, ha, rfl⟩ x hx hxo
    by_contra hQx
    exact w713276 ⟨a, ha, x, hx, hxo, hQx⟩
  have w970995 : ∀ Q Q', B (Q * Q') ⊆ B Q ∩ B Q' := by
    rintro Q Q' a ⟨ha, y, hy, hyo, hQ⟩
    rw [map_mul] at hQ
    exact ⟨⟨ha, y, hy, hyo, left_ne_zero_of_mul hQ⟩, ⟨ha, y, hy, hyo, right_ne_zero_of_mul hQ⟩⟩
  let F : Filter V := ⨅ Q : {Q : MvPolynomial (Fin d) κ // Q ≠ 0}, Filter.principal (B Q)
  have hF : F.NeBot := by
    haveI : Nonempty {Q : MvPolynomial (Fin d) κ // Q ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    refine Filter.iInf_neBot_of_directed' ?_ fun Q => Filter.principal_neBot_iff.2 (w068587 Q.1 Q.2)
    intro Q Q'
    refine ⟨⟨Q.1 * Q'.1, mul_ne_zero Q.2 Q'.2⟩, ?_, ?_⟩ <;> simp only [ge_iff_le, Filter.principal_mono]
    · exact fun a ha => (w970995 _ _ ha).1
    · exact fun a ha => (w970995 _ _ ha).2
  let U : Ultrafilter V := Ultrafilter.of F
  have hU : ∀ Q, Q ≠ 0 → B Q ∈ (U : Filter V) := fun Q hQ =>
    Ultrafilter.of_le F (Filter.mem_iInf_of_mem ⟨Q, hQ⟩ (Filter.mem_principal_self _))
  obtain ⟨y, hy⟩ : ∃ y : V → Fin (r + 1) → κ,
      ∀ᶠ a in (U : Filter V), a ∈ A ∧ c.Has (α a) (y a) ∧ y a o = 1 :=
    ⟨fun a => Classical.epsilon fun y => c.Has (α a) y ∧ y o = 1,
      Filter.mem_of_superset (hU 1 one_ne_zero) fun a ⟨ha, y, hy, hyo, _⟩ =>
        ⟨ha, Classical.epsilon_spec (p := fun y => c.Has (α a) y ∧ y o = 1) ⟨y, hy, hyo⟩⟩⟩
  let η : Fin d → (U : Filter V).Germ κ := fun k => ((fun a => y a (i k) : V → κ) : (U : Filter V).Germ κ)
  have hη : AlgebraicIndependent κ η := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    by_contra w307765
    have h1 := w256977 U (fun a => y a ∘ i) Q
    change aeval (fun k => ((fun a => (y a ∘ i) k : V → κ) : (U : Filter V).Germ κ)) Q = 0 at hQ
    rw [h1, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at hQ
    obtain ⟨a, ⟨-, y', hy', w669814, hQa⟩, ⟨-, hya, w515135⟩, hQ'⟩ := (Filter.Eventually.and (hU Q w307765 : ∀ᶠ a in (U : Filter V), a ∈ B Q) (hy.and hQ)).exists
    rw [huniq hya hy' w515135 w669814] at hQa
    exact hQa hQ'
  have hch : ∀ t : V, ∃ (o' : Fin (r + 1)) (z : V → Fin (r + 1) → κ),
      ∀ᶠ a in (U : Filter V), c.Has (a + t) (z a) ∧ z a o' = 1 := by
    intro t
    have : ∀ᶠ a in (U : Filter V), ∃ o' : Fin (r + 1), ∃ z : Fin (r + 1) → κ, c.Has (a + t) z ∧ z o' = 1 := by
      refine Filter.Eventually.of_forall fun a => ?_
      obtain ⟨x, hx⟩ := c.w345183 (a + t)
      obtain ⟨l, hl⟩ := Function.ne_iff.1 (c.ne_zero hx)
      have hl' : x l ≠ 0 := hl
      refine ⟨l, (x l)⁻¹ • x, (c.w539326 hx).2 ⟨(x l)⁻¹, inv_ne_zero hl', rfl⟩, ?_⟩
      simp [hl']
    obtain ⟨o', ho'⟩ := Ultrafilter.eventually_exists_iff.1 this
    exact ⟨o', fun a => Classical.epsilon fun z => c.Has (a + t) z ∧ z o' = 1,
      ho'.mono fun a h => Classical.epsilon_spec (p := fun z => c.Has (a + t) z ∧ z o' = 1) h⟩
  choose w163234 w882505 hzt using hch
  let ξ : V → Fin (r + 1) → (U : Filter V).Germ κ := fun t l =>
    ((fun a => w882505 t a l : V → κ) : (U : Filter V).Germ κ)
  have hξ : ∀ t (Q : MvPolynomial (Fin (r + 1)) κ),
      aeval (ξ t) Q = ((fun a => eval (w882505 t a) Q : V → κ) : (U : Filter V).Germ κ) :=
    fun t Q => w256977 U (w882505 t) Q
  have hA' : ∀ᶠ a in (U : Filter V), a ∈ A := hy.mono fun a h => h.1
  have w003287 : ∀ t ∈ Θ, w140899 c A (w163234 t) ≤ RingHom.ker (aeval (R := κ) (ξ t)) := by
    intro t ht Q hQ
    rw [RingHom.mem_ker, hξ, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [hA', hzt t] with a ha hza
    exact w154251.1 hQ (a + t) (hA a ha t ht) (w882505 t a) hza.1 hza.2
  have w031074 : ∀ t ∈ Θ, ∀ j, (∀ᶠ a in (U : Filter V), (fun l => eval (w882505 t a) (g j l)) ≠ 0) →
      ∀ᶠ a in (U : Filter V), ∃ u : κ, u ≠ 0 ∧ (fun l => eval (w882505 t a) (g j l)) = u • y a := by
    intro t ht j hj
    filter_upwards [hj, hy, hzt t] with a w110581 hya hza
    have h := w299092 hza.1 j w110581
    rw [map_add, (hΘ t ht).2, add_zero] at h
    exact (c.w539326 hya.2.1).1 h
  have hex : ∀ t ∈ Θ, ∃ j, aeval (ξ t) (g j o) ≠ 0 := by
    intro t ht
    have : ∀ᶠ a in (U : Filter V), ∃ j, (fun l => eval (w882505 t a) (g j l)) ≠ 0 :=
      (hzt t).mono fun a h => w631707 h.1
    obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 this
    refine ⟨j, ?_⟩
    rw [hξ, w247577]
    filter_upwards [w031074 t ht j hj, hy] with a ⟨u, hu, he⟩ hya
    have h1 := congr_fun he o
    simp only [Pi.smul_apply, smul_eq_mul, hya.2.2, mul_one] at h1
    rwa [h1]
  have w502249 : ∀ t ∈ Θ, ∀ j, aeval (ξ t) (g j o) ≠ 0 →
      ∀ k, aeval (ξ t) (g j (i k)) / aeval (ξ t) (g j o) = η k := by
    intro t ht j hj k
    rw [hξ, w247577] at hj
    have hj' : ∀ᶠ a in (U : Filter V), (fun l => eval (w882505 t a) (g j l)) ≠ 0 :=
      hj.mono fun a h he => h (congr_fun he o)
    rw [hξ, hξ, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    filter_upwards [w031074 t ht j hj', hy] with a ⟨u, hu, he⟩ hya
    have h1 := congr_fun he o
    have h2 := congr_fun he (i k)
    simp only [Pi.smul_apply, smul_eq_mul, hya.2.2, mul_one] at h1 h2
    simp only [Pi.div_apply, h1, h2]
    field_simp
  have hinj : Set.InjOn ξ Θ := by
    intro t _ t' _ w654578
    have hl : ∀ l, ∀ᶠ a in (U : Filter V), w882505 t a l = w882505 t' a l :=
      fun l => Filter.Germ.coe_eq.1 (congr_fun w654578 l)
    obtain ⟨a, w264725, hza, w653930⟩ := ((Filter.eventually_all.2 hl).and ((hzt t).and (hzt t'))).exists
    have hz : w882505 t a = w882505 t' a := funext w264725
    rw [hz] at hza
    exact add_left_cancel (c.ext hza.1 w653930.1)
  let pair : V → Fin (r + 1) × Ideal (MvPolynomial (Fin (r + 1)) κ) := fun t => (w163234 t, RingHom.ker (aeval (R := κ) (ξ t)))
  let fj : Fin N → Option (Fin d) → MvPolynomial (Fin (r + 1)) κ := fun j k => k.elim (g j o) fun k => g j (i k)
  have hmem : ∀ t ∈ Θ, pair t ∈ w206550 ∧
      Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ (pair t).2) = d := by
    intro t ht
    obtain ⟨j, hj⟩ := hex t ht
    haveI : (RingHom.ker (aeval (R := κ) (ξ t))).IsPrime := RingHom.ker_isPrime _
    have hle : (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ RingHom.ker (aeval (R := κ) (ξ t))) :=
      w343382 (RingHom.ker (aeval (R := κ) (ξ t))) (ξ t) rfl (fj j) η hη (w502249 t ht j hj)
    exact ⟨⟨RingHom.ker_isPrime _, w003287 t ht, hle⟩, le_antisymm (w461064 _ (w003287 t ht)) hle⟩
  have hmaps : ∀ t ∈ Θ, pair t ∈ hfin.toFinset := fun t ht => hfin.mem_toFinset.2 (hmem t ht).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rcases (Θ.filter fun t => pair t = p).eq_empty_or_nonempty with hT | ⟨t₁, ht₁⟩
  · rw [hT]
    simp
  have w441061 : ∀ t ∈ Θ.filter (fun t => pair t = p), RingHom.ker (aeval (R := κ) (ξ t)) = p.2 :=
    fun t ht => by rw [← (Finset.mem_filter.1 ht).2]
  have w467884 := (Finset.mem_filter.1 ht₁).1
  obtain ⟨j, hj⟩ := hex t₁ w467884
  have w371800 : p.2.IsPrime := by rw [← w441061 t₁ ht₁]; exact RingHom.ker_isPrime _
  have w592256 : Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ p.2) = d := by
    rw [← w441061 t₁ ht₁]; exact (hmem t₁ w467884).2
  have hnz : ∀ t ∈ Θ.filter (fun t => pair t = p), aeval (ξ t) (g j o) ≠ 0 := by
    intro t ht hz
    apply hj
    have h' : g j o ∈ RingHom.ker (aeval (R := κ) (ξ t)) := hz
    rw [w441061 t ht, ← w441061 t₁ ht₁] at h'
    exact h'
  refine w095606 p.2 w371800 w592256 D (fj j) hD (fun k => ?_) _ η hη _ ξ
    (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) w441061 hnz
    fun t ht => w502249 t (Finset.mem_filter.1 ht).1 j (hnz t ht)
  cases k <;> exact w192123 _ _

end w387988.w430892.w316152
