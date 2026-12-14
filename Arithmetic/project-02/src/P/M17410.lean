import P.M45104
import P.M48746
import P.M27785
import P.M04026

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w494574.w570755
open w541206 w742786

section Rational

variable {ι A : Type} [CommRing A] [Algebra ℂ A] {e : Module.Basis ι ℂ A} {K : Subfield ℂ}

private theorem w021647 (j : ι) : w731894 e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

private theorem w839400 (hm : ∀ i j, w731894 e K (e i * e j)) {y z : A} (hy : w731894 e K y)
    (hz : w731894 e K z) : w731894 e K (y * z) := fun l => by
  rw [← e.linearCombination_repr y, ← e.linearCombination_repr z, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
  simp only [map_sum, Finsupp.finsetSum_apply]
  refine K.sum_mem fun i _ => K.sum_mem fun j _ => ?_
  rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact K.mul_mem (K.mul_mem (hy i) (hz j)) (hm i j l)

private theorem w145994 : w022258 e K ⊤ := fun y _ => by
  rw [← e.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, w021647 i⟩)

private theorem w278628 (hm : ∀ i j, w731894 e K (e i * e j)) {I J : Ideal A}
    (hI : w022258 e K I) (w513829 : w022258 e K J) : w022258 e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (w513829 b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, w573381, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 w573381.1, w839400 hm hu.2 w573381.2⟩

private theorem w190215 (h₁ : w731894 e K 1) (hm : ∀ i j, w731894 e K (e i * e j))
    (l : List (A →ₐ[ℂ] ℂ)) (hl : ∀ x ∈ l, ∀ i, x (e i) ∈ K) :
    w022258 e K (l.map fun x => RingHom.ker x).prod := by
  induction l with
  | nil => simpa [Ideal.one_eq_top] using w145994
  | cons x l ih =>
    have hx := w723491 h₁ hm x x (hl x (by simp)) (hl x (by simp)) 1 0
    rw [pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top] at hx
    rw [List.map_cons, List.prod_cons]
    exact w278628 hm hx (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

end Rational

private theorem w498505 (K : Subfield ℂ) (s : Set ℂ) : ∃ K₁ : IntermediateField K ℂ,
    Algebra.trdeg K K₁ ≤ Cardinal.mk s ∧ ∀ z, IsAlgebraic (Algebra.adjoin K s) z → z ∈ K₁ := by
  let K₁ : IntermediateField K ℂ :=
    ((Subalgebra.algebraicClosure (Algebra.adjoin K s) ℂ).restrictScalars K).toIntermediateField
      fun _ hz => IsAlgebraic.inv hz
  refine ⟨K₁, ?_, fun z hz => hz⟩
  have : FaithfulSMul K K₁ := (faithfulSMul_iff_algebraMap_injective K K₁).2 (algebraMap K K₁).injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K K₁
  have hi : AlgebraicIndependent K fun b : B => (b.1 : ℂ) := hB.1.map' (f := K₁.val) Subtype.val_injective
  have hsub : range (fun b : B => (b.1 : ℂ)) ⊆ (AlgebraicIndependent.matroid K ℂ).closure s := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨b, rfl⟩
    exact b.1.2
  have hind : (AlgebraicIndependent.matroid K ℂ).Indep (range fun b : B => (b.1 : ℂ)) := hi.to_subtype_range
  rw [← hB.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ hi.injective]
  exact (hind.cardinalMk_le_cRk_of_subset hsub).trans
    ((Matroid.cRk_closure _ _).trans_le (Matroid.cRk_le_cardinalMk _ _))

private theorem w495374 {K : Subfield ℂ} {s : Set ℂ} {t z : ℂ} (ht : t ∈ Algebra.adjoin K s)
    {p : ℂ[X][X]} (hp : p.Monic) (hK : ∀ m n, (p.coeff m).coeff n ∈ K) (hz : p.eval₂ (evalRingHom t) z = 0) :
    IsAlgebraic (Algebra.adjoin K s) z := by
  have hl : p.map (evalRingHom t) ∈ lifts (algebraMap (Algebra.adjoin K s) ℂ) := by
    refine (lifts_iff_coeff_lifts _).2 fun m => ⟨⟨(p.map (evalRingHom t)).coeff m, ?_⟩, rfl⟩
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact sum_mem fun n _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, hK m n⟩ : K)) (pow_mem ht n)
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl (hp.map _)
  exact IsIntegral.isAlgebraic ⟨q, hm, by rw [← eval_map, hq, eval_map, hz]⟩

private theorem w900925 {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι]
    (e : Module.Basis ι ℂ A) (ψ : A)
    (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0) (t : ℂ) :
    ∃ K₀ : Subfield ℂ, (K₀ : Set ℂ).Countable ∧ w731894 e K₀ 1 ∧ (∀ i j, w731894 e K₀ (e i * e j)) ∧
      ∀ U : Set ℂ, U.Finite → ∃ K₁ : IntermediateField K₀ ℂ, Algebra.trdeg K₀ K₁ ≤ U.ncard ∧
        ∀ x : A →ₐ[ℂ] ℂ, (x ψ = t ∨ x ψ ∈ U) → ∀ i, x (e i) ∈ K₁ := by
  choose p hp hp0 using fun i => hψ (e i)
  let G : Set ℂ := range (e.repr 1) ∪ range (fun q : ι × ι × ι => e.repr (e q.1 * e q.2.1) q.2.2) ∪
    range (fun q : ι × ℕ × ℕ => ((p q.1).coeff q.2.1).coeff q.2.2) ∪ {t}
  have hG : G.Countable :=
    (((countable_range _).union (countable_range _)).union (countable_range _)).union (countable_singleton t)
  refine ⟨Subfield.closure G, Cardinal.le_aleph0_iff_set_countable.1 ((Subfield.cardinalMk_closure_le_max G).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 hG) le_rfl)),
    fun i => Subfield.subset_closure (.inl (.inl (.inl ⟨i, rfl⟩))),
    fun i j l => Subfield.subset_closure (.inl (.inl (.inr ⟨(i, j, l), rfl⟩))), fun U hU => ?_⟩
  obtain ⟨K₁, h₁, h₂⟩ := w498505 (Subfield.closure G) U
  refine ⟨K₁, h₁.trans_eq (Set.cast_ncard hU).symm, fun x hx i => h₂ _ (w495374 (t := x ψ) ?_ (hp i)
    (fun m n => Subfield.subset_closure (.inl (.inr ⟨(i, m, n), rfl⟩))) ?_)⟩
  · rcases hx with hx | hx
    · rw [hx]
      exact Subalgebra.algebraMap_mem _ (⟨t, Subfield.subset_closure (.inr rfl)⟩ : Subfield.closure G)
    · exact Algebra.subset_adjoin hx
  · have h := congrArg x.toRingHom (hp0 i)
    rw [hom_eval₂, map_zero] at h
    convert h using 2
    ext <;> simp

private theorem w116108 (w691979 : w615724) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι]
    (e : Module.Basis ι ℂ A) (ψ : A)
    (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0) (t : ℂ)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (l : List (A →ₐ[ℂ] ℂ)) (U : Set ℂ) (c : ℕ), U.Finite → U.ncard < c →
      (∀ x ∈ l, x ψ = t ∨ x ψ ∈ U) → Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = (c + 1 : ℕ) →
      Subalgebra.toSubmodule (w598649 (l.map fun x => RingHom.ker x).prod) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ (l.map fun x => RingHom.ker x).prod := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := w900925 e ψ hψ t
  obtain ⟨a, ha⟩ := w541597 K₀ hK s
  refine ⟨a, fun l U c hU hUc hl hr hsup β hβ => ?_⟩
  obtain ⟨K₁, w592256, hx⟩ := hS U hU
  have hle : ∀ y, w731894 e K₀ y → w731894 e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have w477261 := w216144 (hle _ h₁) (w190215 (hle _ h₁)
    (fun i j => hle _ (hm i j)) l fun y hy => hx y (hl y hy))
  refine w691979 ι A e K₀ K₁ {w | w ∈ w598649 (l.map fun x => RingHom.ker x).prod ∧ w731894 e K₁.toSubfield w}
    s i₀ a c ha (fun w hw => hw.2) (w592256.trans_lt (by exact_mod_cast hUc))
    (by rw [w477261, w676006 hr]) (by rw [w477261, hsup]) ?_
  rw [w477261]
  exact w931103.2 ⟨β, hβ⟩

private theorem w705868 {A : Type} [CommRing A] [Algebra ℂ A] {x y : A →ₐ[ℂ] ℂ} (h : x ≠ y) :
    IsCoprime (RingHom.ker x) (RingHom.ker y) := by
  have hmax : ∀ z : A →ₐ[ℂ] ℂ, (RingHom.ker z).IsMaximal := fun z =>
    RingHom.ker_isMaximal_of_surjective z fun c => ⟨algebraMap ℂ A c, by simp⟩
  refine Ideal.isCoprime_iff_sup_eq.2 ((hmax x).coprime_of_ne (hmax y) fun hk => h (AlgHom.ext fun w => ?_))
  have hw : w - algebraMap ℂ A (x w) ∈ RingHom.ker x := by simp [RingHom.mem_ker]
  rw [hk, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hw
  exact hw.symm

theorem w240299 : w264411 := by
  intro E co g k C x f hC hn hk hf
  have cl := E.w357698
  have w733344 := E.w340082
  have fl := E.w474180
  obtain ⟨e, he⟩ := v059528 cl hC
  have hA := w733344.1 g C hC
  have w328243 : ∀ j, 2 * g ≤ j → j ∉ C.w658876 := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have w295639 : ∀ j (hj : 2 * g ≤ j), w371391 j (e ⟨j, w328243 j hj⟩).1 := fun j hj => by
    simpa using w592163 cl hC e he hj (w328243 j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (w295639 k (by omega)) (w295639 (k + 1) (by omega))
  have hr := (co _ k _ b₀ hb₀ hn).1
  obtain ⟨⟨b₁, hb₁⟩, -⟩ := fl _ g (k + 1) f _ hA (by omega) hf (w295639 (k + 2) (by omega))
  obtain ⟨a, ha⟩ := w116108 E.avoid e f hb₁.w153105 (x f)
    ((Finset.range k).subtype (· ∉ C.w658876)) ⟨k, w328243 k (by omega)⟩
  have hφ := w592163 cl hC e he (by omega) (w328243 k (by omega)) a
  set φ : C.ring := e ⟨k, w328243 k (by omega)⟩ + ∑ i, a i • e i with w121837
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k φ _ hA (by omega) hφ (w295639 (k + 1) (by omega))
  have key : ∀ (l : List (C.ring →ₐ[ℂ] ℂ)) (U : Set ℂ) (c : ℕ), U.Finite → U.ncard < c → c ≤ 2 →
      (∀ y ∈ l, y f = x f ∨ y f ∈ U) → l.length = c + 1 →
        φ - algebraMap ℂ C.ring (x φ) ∉ (l.map fun y => RingHom.ker y).prod := by
    intro l U c hU hUc w009678 hl hlen
    have hrk : Module.rank ℂ (C.ring ⧸ (l.map fun y => RingHom.ker y).prod) = (c + 1 : ℕ) := by rw [hr l, hlen]
    exact ha l U c hU hUc hl hrk
      (w020598 cl w733344 hC e he _ (w676006 hrk) (by omega) (by omega)) _
  have hmem : ∀ y ∈ w715738 φ (x φ), φ - algebraMap ℂ C.ring (x φ) ∈ RingHom.ker y := fun y hy => by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, show y φ = x φ from hy, Algebra.algebraMap_self_apply, sub_self]
  have hx : x ∈ w715738 φ (x φ) := rfl
  refine ⟨φ, hφ, ?_, ?_⟩
  · by_contra hlt
    obtain ⟨z, hz⟩ := (co _ k φ b hb hn).2 (x φ) (not_le.1 hlt)
    by_cases hzx : z = x
    · subst hzx
      exact key [z, z] ∅ 1 finite_empty (by simp) (by norm_num) (by simp) rfl (by simpa [pow_two] using hz)
    · refine key [x, z, z] {z f} 2 (finite_singleton _) (by simp) le_rfl (by simp) rfl ?_
      have h := Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1 (w705868 (Ne.symm hzx)).pow_right)
        (I := RingHom.ker x) (J := RingHom.ker z ^ 2)
      simpa [← pow_two, h] using And.intro (hmem x hx) hz
  · intro y hy y' hy' w315725
    by_contra w713276
    by_cases hyx : y = x
    · subst hyx
      refine key [y, y'] ∅ 1 finite_empty (by simp) (by norm_num) (by simp [w315725]) rfl ?_
      simpa [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1 (w705868 w713276))]
        using And.intro (hmem y hy) (hmem y' hy')
    by_cases hyx' : y' = x
    · subst hyx'
      refine key [y', y] ∅ 1 finite_empty (by simp) (by norm_num) (by simp [w315725]) rfl ?_
      simpa [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1 (w705868 (Ne.symm w713276)))]
        using And.intro (hmem y' hy') (hmem y hy)
    refine key [x, y, y'] {y f} 2 (finite_singleton _) (by simp) le_rfl (by simp [w315725]) rfl ?_
    have h₁ := Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1 (w705868 w713276))
    have h₂ := Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1
      ((w705868 (Ne.symm hyx)).mul_right (w705868 (Ne.symm hyx'))))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h₂, h₁]
    exact ⟨hmem x hx, hmem y hy, hmem y' hy'⟩

end w439130.w705092.w494574.w570755
