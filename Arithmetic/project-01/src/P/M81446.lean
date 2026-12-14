import Mathlib

noncomputable section

open MvPolynomial Set

namespace w675311.w276988

variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K]

theorem w107538 [Fintype σ] (D : Derivation k K K) (z : σ → K) (F : MvPolynomial σ k) :
    D (aeval z F) = ∑ j, aeval z (pderiv j F) * D (z j) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp [a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, a, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, pderiv_X,
      Pi.single_apply, apply_ite (aeval z), map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

theorem w270753 [Fintype ι] [Finite σ] (w : ι → σ → K) : ∃ (κ : Type) (_ : Fintype κ) (a : κ → σ),
    LinearIndependent K (fun l i => w i (a l)) ∧ ∀ t : ι → K, (∀ l, ∑ i, t i * w i (a l) = 0) → ∀ j, ∑ i, t i * w i j = 0 := by
  obtain ⟨κ, a, i, s, l⟩ := exists_linearIndependent' K fun j i => w i j
  have := Finite.of_injective a i
  refine ⟨κ, Fintype.ofFinite κ, a, l, fun t h j => ?_⟩
  have e : ∀ c : ι → K, Fintype.linearCombination K t c = ∑ i, t i * c i := fun c => by
    simp [Fintype.linearCombination_apply, mul_comm]
  exact (e _).symm.trans ((Submodule.span_le (p := LinearMap.ker (Fintype.linearCombination K t))).2
    (range_subset_iff.2 fun l => (e _).trans (h l)) (s.ge (Submodule.subset_span ⟨j, rfl⟩)))

theorem w323419 [PerfectField k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (s : Finset K) (hs : LinearIndepOn k _root_.id (s : Set K)) :
    LinearIndepOn k (· ^ p) (s : Set K) := by
  have : ExpChar k p := .prime hp.out
  have : CharP K p := .of_ringHom_of_ne_zero (algebraMap k K) p hp.out.ne_zero
  apply hs.map_of_injective_injective (frobeniusEquiv k p).symm (frobenius K p).toAddMonoidHom
  · simp
  · simp
  · intro r m
    change frobenius K p _ = r • frobenius K p m
    rw [frobenius_def, frobenius_def, smul_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem v777704 [PerfectField k] [Fintype σ] (D : ι → Derivation k K K) {z : σ → K}
    (h : LinearIndependent K fun j i => D i (z j)) : AlgebraicIndependent k z := by
  by_contra n
  rw [algebraicIndependent_iff] at n
  push Not at n
  obtain ⟨F, ⟨w459039, w042989⟩, m⟩ := exists_minimalFor_of_wellFoundedLT (fun F : MvPolynomial σ k => aeval z F = 0 ∧ F ≠ 0) totalDegree n
  have HF : ∀ F' : MvPolynomial σ k, F' ≠ 0 → aeval z F' = 0 → F.totalDegree ≤ F'.totalDegree := fun F' a b =>
    (le_total _ _).elim id (m ⟨b, a⟩)
  have d : ∀ j, pderiv j F = 0 := fun j => by_contra fun u => by
    have a := HF _ u (Fintype.linearIndependent_iff.1 h (fun j => aeval z (pderiv j F)) (funext fun i => by
      simpa [w459039] using (w107538 (D i) z F).symm) j)
    obtain ⟨α, p, q⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 u) fun s => s.sum fun _ e => e
    have b := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv F α ▸ mem_support_iff.1 p)))
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at b
    have : (pderiv j F).totalDegree = α.sum fun _ e => e := q
    omega
  have c : ∀ j, ∀ α ∈ F.support, (α j : k) = 0 := fun j α p => by_contra fun u => by
    have a : 1 ≤ α j := Nat.one_le_iff_ne_zero.2 fun z => u (by rw [z, Nat.cast_zero])
    have := coeff_pderiv (i := j) F (α - .single j 1)
    rw [d, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 a), Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_pred a,
      sub_add_cancel] at this
    exact mul_ne_zero (mem_support_iff.1 p) u this.symm
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · have e := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff σ F).2 fun α p j => Nat.cast_eq_zero.1 (c j α p))
    rw [e, aeval_C, map_eq_zero] at w459039
    exact w042989 (by rw [e, w459039, C_0])
  obtain ⟨j, α, a, b⟩ := exists_mem_support_not_dvd_of_forall_totalDegree_le p hp.out (w323419 p) HF w042989 w459039
  exact b ((CharP.cast_eq_zero_iff k p _).1 (c j α a))

theorem up [Finite σ] [Fintype ι] {y : σ → K} (top : IntermediateField.adjoin k (range y) = ⊤) (w : ι → σ → K)
    (h : ∀ δ : Derivation k K K, (fun j => δ (y j)) ∈ Submodule.span K (range w)) : Algebra.trdeg k K ≤ Fintype.card ι := by
  obtain ⟨κ, _, a, l, c⟩ := w270753 w
  let L := IntermediateField.adjoin k (range (y ∘ a))
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.1 ⟨(finite_range y).toFinset, by simpa using top⟩
  have := Algebra.EssFiniteType.of_comp k L K
  have z : ∀ δ : Derivation L K K, δ = 0 := fun δ => by
    obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (h (δ.restrictScalars k))
    have e : ∀ j, ∑ i, t i * w i j = δ (y j) := fun j => by simpa using congrFun e j
    have u := c t fun l => (e _).trans (δ.map_algebraMap ⟨_, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩)
    ext x
    have m : x ∈ IntermediateField.adjoin k (range y) := top.ge trivial
    rw [Derivation.zero_apply]
    induction m using IntermediateField.adjoin_induction with
    | mem x p => exact p.elim fun j q => q ▸ (e j).symm.trans (u j)
    | algebraMap r => exact (δ.restrictScalars k).map_algebraMap r
    | add x y _ _ p q => rw [map_add, p, q, add_zero]
    | inv x _ p => rw [δ.leibniz_inv, p, smul_zero]
    | mul x y _ _ p q => rw [δ.leibniz, p, q, smul_zero, smul_zero, add_zero]
  have : Algebra.FormallyUnramified L K := ⟨subsingleton_of_forall_eq 0 fun v =>
    (Module.forall_dual_apply_eq_zero_iff K v).1 fun φ => by
      rw [show φ = 0 from (KaehlerDifferential.linearMapEquivDerivation L K).map_eq_zero_iff.1 (z _), LinearMap.zero_apply]⟩
  have := Algebra.FormallyUnramified.isSeparable L K
  have := IntermediateField.isAlgebraic_adjoin_iff_top.1 (Algebra.IsSeparable.isAlgebraic L K)
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (range (y ∘ a))).trans (Cardinal.mk_range_le.trans ?_)
  rw [Cardinal.mk_fintype, Nat.cast_le, ← Module.finrank_fintype_fun_eq_card K (η := ι)]
  exact l.fintype_card_le_finrank

theorem w348245 {B : Type} (L : Type) [CommRing B] [IsDomain B] [Algebra k B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L]
    [IsScalarTower k B L] (π : MvPolynomial σ k →ₐ[k] B) (s : Function.Surjective π) : ∃ y : σ → L,
      IntermediateField.adjoin k (range y) = ⊤ ∧ (∀ f, aeval y f = 0 ↔ π f = 0) ∧ Algebra.trdeg k B ≤ Algebra.trdeg k L := by
  have i := IsFractionRing.injective B L
  obtain ⟨y, hy⟩ : ∃ y : σ → L, ∀ f, aeval y f = algebraMap B L (π f) :=
    ⟨_, fun f => (DFunLike.congr_fun (aeval_unique ((IsScalarTower.toAlgHom k B L).comp π)) f).symm⟩
  refine ⟨y, eq_top_iff.2 fun z _ => ?_, fun f => by rw [hy, map_eq_zero_iff _ i],
    trdeg_le_of_injective (IsScalarTower.toAlgHom k B L) i⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  have : ∀ a : B, algebraMap B L a ∈ IntermediateField.adjoin k (range y) := fun a => by
    obtain ⟨g, rfl⟩ := s a
    exact IntermediateField.algebra_adjoin_le_adjoin k _ ((Algebra.adjoin_range_eq_range_aeval k y).ge ⟨g, hy g⟩)
  exact div_mem (this a) (this b)

theorem w217481 {B : Type} [CommRing B] [IsDomain B] [Algebra k B] (π : MvPolynomial σ k →ₐ[k] B) (s : Function.Surjective π) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (y : σ → L),
      IntermediateField.adjoin k (range y) = ⊤ ∧ (∀ f, aeval y f = 0 ↔ π f = 0) ∧ Algebra.trdeg k B ≤ Algebra.trdeg k L :=
  ⟨FractionRing B, _, _, w348245 (FractionRing B) π s⟩

theorem inj {B : Type} [CommRing B] [IsDomain B] [Algebra k B] [Fintype ι] (ψ : B →ₐ[k] K) (b : ι → B)
    (u : AlgebraicIndependent k (ψ ∘ b)) (t : Algebra.trdeg k B ≤ Fintype.card ι) (s : B) (h : ψ s = 0) : s = 0 := by
  have v := (AlgebraicIndependent.of_comp ψ u).isTranscendenceBasis_of_trdeg_le_of_finite (by rwa [Cardinal.mk_fintype])
  by_contra m
  obtain ⟨⟨r, p⟩, w575353, d⟩ := (v.isAlgebraic.1 s).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero m)
  obtain ⟨Q, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k _).le p
  have d := map_dvd ψ d
  rw [h, zero_dvd_iff] at d
  have q : Q = 0 := algebraicIndependent_iff.1 u Q ((comp_aeval_apply _ ψ Q).symm.trans d)
  exact w575353 (Subtype.ext (by simp [q]))

theorem v044035 [PerfectField k] [Fintype σ] [Fintype ι] [Nonempty ι] (P : Ideal (MvPolynomial σ k)) [P.IsPrime] (x : σ → K)
    (D : ι → Derivation k K K) (h : ∀ (K : Type) [Field K] [Algebra k K] (y : σ → K), y ≠ 0 → (∀ f ∈ P, aeval y f = 0) →
      ∃ w : ι → σ → K, ∀ v : σ → K, (∀ f ∈ P, ∑ i, aeval y (pderiv i f) * v i = 0) → v ∈ Submodule.span K (range w))
    (hx : ∀ f ∈ P, aeval x f = 0) (li : LinearIndependent K fun i j => D i (x j)) (f : MvPolynomial σ k) (hf : aeval x f = 0) :
    f ∈ P := by
  obtain ⟨L, _, _, y, top, w253539, le⟩ := w217481 _ (Ideal.Quotient.mkₐ_surjective k P)
  have w253539 : ∀ f, aeval y f = 0 ↔ f ∈ P := fun f => (w253539 f).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨w, hw⟩ := h _ y (fun z => li.ne_zero (Classical.arbitrary ι) (funext fun l => by
    rw [← aeval_X (R := k) x l, hx _ ((w253539 _).1 ((aeval_X y l).trans (congrFun z l))), map_zero]
    rfl)) fun f => (w253539 f).2
  have t := up top w fun δ => hw _ fun f m => by rw [← w107538, (w253539 f).2 m, map_zero]
  obtain ⟨κ, _, a, l, c⟩ := w270753 fun i j => D i (x j)
  have n : Fintype.card ι ≤ Fintype.card κ := by
    rw [← Module.finrank_fintype_fun_eq_card K (η := κ)]
    refine LinearIndependent.fintype_card_le_finrank (b := fun i l => D i (x (a l))) (Fintype.linearIndependent_iff.2 fun t q => ?_)
    exact Fintype.linearIndependent_iff.1 li t (funext fun j => by simpa using c t (fun l => by simpa using congrFun q l) j)
  obtain ⟨ψ, e⟩ : ∃ ψ : (MvPolynomial σ k ⧸ P) →ₐ[k] K, ∀ f, ψ (Ideal.Quotient.mk P f) = aeval x f :=
    ⟨Ideal.Quotient.liftₐ P (aeval x) hx, fun _ => rfl⟩
  refine Ideal.Quotient.eq_zero_iff_mem.1 (inj ψ (fun l => Ideal.Quotient.mk P (X (a l))) ?_
    ((le.trans t).trans (Nat.cast_le.2 n)) _ ((e f).trans hf))
  rw [show ψ ∘ (fun l => Ideal.Quotient.mk P (X (a l))) = x ∘ a from funext fun l => (e _).trans (aeval_X x (a l))]
  exact v777704 D l

end w675311.w276988
