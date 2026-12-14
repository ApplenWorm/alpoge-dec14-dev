import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w712138.S
open Set TensorProduct MvPolynomial IntermediateField
variable {k F L L' P σ ν : Type} [Field k] [Field F] [Field L] [Field L'] [Algebra k L]
section
variable {x : Option σ → L}
theorem top (x : Option σ → L) : adjoin k (range x) = (adjoin (adjoin k (range (x ∘ some))) {x none}).restrictScalars k := by
  rw [adjoin_adjoin_left, Option.range_eq, union_singleton]
theorem v201174 (h : AlgebraicIndependent k (x ∘ some)) {R : MvPolynomial (Option σ) k} (n : R ≠ 0) (z : aeval x R = 0) :
    IsIntegral (adjoin k (range (x ∘ some))) (x none) ∧ (minpoly (adjoin k (range (x ∘ some))) (x none)).natDegree ≤ R.degreeOf none := by
  let f : MvPolynomial σ k →ₐ[k] adjoin k (range (x ∘ some)) := aeval fun i => ⟨x (some i), subset_adjoin k _ ⟨i, rfl⟩⟩
  have c : (adjoin k (range (x ∘ some))).val.comp f = aeval (x ∘ some) := MvPolynomial.algHom_ext fun i => by simp [f]
  have i : Function.Injective f.toRingHom := fun a b q => h ((AlgHom.congr_fun c a).symm.trans ((congrArg Subtype.val q).trans (AlgHom.congr_fun c b)))
  have r : (optionEquivLeft k σ R).map f.toRingHom ≠ 0 := (Polynomial.map_ne_zero_iff i).2 ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 n)
  have e : Polynomial.aeval (x none) ((optionEquivLeft k σ R).map f.toRingHom) = 0 := Eq.trans (by
    clear r n z
    induction R using MvPolynomial.induction_on with
    | C a => simp [optionEquivLeft_C, ← IsScalarTower.algebraMap_apply]
    | add p q a b => simp only [map_add, Polynomial.map_add, a, b]
    | mul_X p i a =>
      simp only [map_mul, Polynomial.map_mul, a]
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, f]) z
  exact ⟨IsAlgebraic.isIntegral ⟨_, r, e⟩, (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ r e)).trans (Polynomial.natDegree_map_le.trans (natDegree_optionEquivLeft ..).le)⟩
theorem w718892 [Fintype ν] {θ : L} (i : IsIntegral k θ) {c : ν → L} (m : ∀ n, c n ∈ adjoin k {θ}) (h : LinearIndependent k c) : Fintype.card ν ≤ (minpoly k θ).natDegree := by
  have := adjoin.finiteDimensional i
  rw [← adjoin.finrank i]
  exact (LinearIndependent.of_comp (v := fun n => (⟨c n, m n⟩ : adjoin k {θ})) (adjoin k {θ}).val.toLinearMap h).fintype_card_le_finrank
theorem up [Fintype ν] (i : IsIntegral (adjoin k (range (x ∘ some))) (x none)) {c : ν → L} (m : ∀ n, c n ∈ adjoin k (range x)) (h : LinearIndependent (adjoin k (range (x ∘ some))) c) :
    Fintype.card ν ≤ (minpoly (adjoin k (range (x ∘ some))) (x none)).natDegree := by
  rw [top] at m
  exact w718892 i m h
theorem eq (i : IsIntegral (adjoin k (range (x ∘ some))) (x none)) {C : IntermediateField k L} (m : ∀ o, x o ∈ C) (h : ∀ (ν : Type) [Fintype ν] (c : ν → L), (∀ n, c n ∈ C) →
    LinearIndependent (adjoin k (range (x ∘ some))) c → Fintype.card ν ≤ (minpoly (adjoin k (range (x ∘ some))) (x none)).natDegree) : adjoin k (range x) = C := by
  have l : adjoin k (range (x ∘ some)) ≤ C := adjoin_le_iff.2 (range_subset_iff.2 fun _ => m _)
  have r := rank_le (M := extendScalars l) fun s a => (Fintype.card_coe s).ge.trans (h s _ (fun n => n.1.2) (a.map' (extendScalars l).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)))
  have := Module.rank_lt_aleph0_iff.1 (r.trans_lt Cardinal.natCast_lt_aleph0)
  rw [top, eq_of_le_of_finrank_le (adjoin_simple_le_iff.2 (m none) : _ ≤ extendScalars l) ((Module.finrank_le_of_rank_le r).trans (adjoin.finrank i).ge), extendScalars_restrictScalars]
end
section
variable [Fintype ν] {x : σ → L} {c : ν → L}
variable (k x c) in
def w287700 : Prop := ∀ Q : ν → MvPolynomial σ k, ∑ n, aeval x (Q n) * c n = 0 → Q = 0
theorem w938328 : w287700 k x c ↔ LinearIndependent k fun z : (_ : ν) × (σ →₀ ℕ) => (z.2.prod fun i e => x i ^ e) * c z.1 := by
  classical
  let Φ : (ν → MvPolynomial σ k) →ₗ[k] L := ∑ n, LinearMap.mulRight k (c n) ∘ₗ (aeval x).toLinearMap ∘ₗ LinearMap.proj n
  let B := Pi.basis fun _ : ν => basisMonomials σ k
  have e : Φ ∘ B = fun z : (_ : ν) × (σ →₀ ℕ) => (z.2.prod fun i e => x i ^ e) * c z.1 := funext fun z => by
    simp [Φ, B, Pi.single_apply, apply_ite (aeval x), aeval_monomial]
  have i : w287700 k x c ↔ Function.Injective Φ := by rw [injective_iff_map_eq_zero]; simp [w287700, Φ]
  rw [i, ← e]
  exact ⟨fun h => B.linearIndependent.map' Φ (LinearMap.ker_eq_bot.2 h), LinearMap.injective_of_linearIndependent B.span_eq⟩
theorem w535553 (a : AlgebraicIndependent k x) (h : LinearIndependent (adjoin k (range x)) c) : w287700 k x c := fun Q z => funext fun n => algebraicIndependent_iff.1 a _
  (congrArg Subtype.val (Fintype.linearIndependent_iff.1 h (fun n => ⟨aeval x (Q n), algebra_adjoin_le_adjoin k _ ((Algebra.adjoin_range_eq_range_aeval k x).ge ⟨_, rfl⟩)⟩) z n))
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w209985 (h : w287700 k x c) : LinearIndependent (adjoin k (range x)) c := (LinearIndependent.iff_fractionRing (Algebra.adjoin k (range x)) _).1 (Fintype.linearIndependent_iff.2 fun g z n => by
  choose Q hQ using fun n => (Algebra.adjoin_range_eq_range_aeval k x).le (g n).2
  exact Subtype.ext ((hQ n).symm.trans (by rw [h Q (Eq.trans (Finset.sum_congr rfl fun n _ => congrArg (· * _) (hQ n)) z)]; exact map_zero _)))
theorem w560915 : w287700 k x (fun _ : Unit => 1) ↔ AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff]
  exact ⟨fun h Q z => congrFun (h (fun _ => Q) (by simpa using z)) (), fun h Q z => funext fun _ => h _ (by simpa using z)⟩
end
variable [CommRing P] [Algebra k P] [Algebra k F] [Algebra F L'] [Algebra k L'] [IsScalarTower k F L'] (e : P →ₐ[k] F) (j : L →ₐ[k] L')
def w456816 : P ⊗[k] L →ₐ[k] L' := Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k F L').comp e) j fun _ _ => .all _ _
theorem w264005 (r : P) (a : L) : w456816 e j (r ⊗ₜ a) = e r • j a := (Algebra.smul_def _ _).symm
def v325187 (l : L →ₗ[k] k) : P ⊗[k] L →ₗ[k] P := (TensorProduct.rid k P).toLinearMap ∘ₗ l.lTensor P
variable {e j}
theorem w665591 {l : L →ₗ[k] k} {l' : L' →ₗ[F] F} (h : ∀ a, l' (j a) = algebraMap k F (l a)) (x : P ⊗[k] L) : l' (w456816 e j x) = e (v325187 l x) := by
  induction x with
  | tmul r a => rw [w264005, map_smul, h, show v325187 l (r ⊗ₜ a) = l a • r from rfl, map_smul, smul_eq_mul, mul_comm, ← Algebra.smul_def]
  | add x y a b => simp only [map_add, a, b]
theorem w666408 {x : P ⊗[k] L} (h : ∀ l, e (v325187 l x) = 0) : w456816 e j x = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k L
  obtain ⟨v, rfl⟩ := eq_repr_basis_right b x
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i m => ?_
  have := h (b.coord i)
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem i m fun i' _ n => by simp [v325187, n.symm]] at this
  rw [w264005, show e (v i) = 0 by simpa [v325187] using this, zero_smul]
variable (ld : ∀ (ι : Type) (ψ : ι → L), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ))
include ld
theorem ext (l : L →ₗ[k] k) : ∃ l' : L' →ₗ[F] F, ∀ a, l' (j a) = algebraMap k F (l a) := by
  let b := Module.Basis.ofVectorSpace k L
  obtain ⟨g, h⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (ld _ b b.linearIndependent))
  refine ⟨Finsupp.linearCombination F (algebraMap k F ∘ l ∘ b) ∘ₗ g, LinearMap.congr_fun (b.ext (f₁ := (Finsupp.linearCombination F (algebraMap k F ∘ l ∘ b) ∘ₗ g).restrictScalars k ∘ₗ j.toLinearMap)
    (f₂ := Algebra.linearMap k F ∘ₗ l) fun i => ?_)⟩
  have : g (j (b i)) = Finsupp.single i 1 := by simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  simp [this]
theorem v430934 [Finite ν] {s : P →ₐ[k] k} (hs : ∀ r, e r = 0 → s r = 0) {t : ν → P ⊗[k] L} (h : LinearIndependent k (w456816 s (.id k L) ∘ t)) : LinearIndependent F (w456816 e j ∘ t) := by
  classical
  have := Fintype.ofFinite ν
  obtain ⟨g, q⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 h)
  choose l' hl using fun a => ext ld (Finsupp.lapply a ∘ₗ g)
  let M : Matrix ν ν P := .of fun a b => v325187 (Finsupp.lapply a ∘ₗ g) (t b)
  have d : (e.mapMatrix M).det ≠ 0 := fun z => by
    have := hs _ ((AlgHom.map_det e M).trans z)
    rw [AlgHom.map_det, show s.mapMatrix M = 1 from Matrix.ext fun a b => (w665591 (j := .id k L) (l' := Finsupp.lapply a ∘ₗ g) (fun _ => rfl) _).symm.trans (by
      have : g (w456816 s (.id k L) (t b)) = Finsupp.single b 1 := by simpa using LinearMap.congr_fun q (Finsupp.single b 1)
      simp [this, Matrix.one_apply, Finsupp.single_apply, eq_comm]), Matrix.det_one] at this
    exact one_ne_zero this
  refine Fintype.linearIndependent_iff.2 fun c z => congrFun (Matrix.eq_zero_of_mulVec_eq_zero d (funext fun a => ?_))
  have := congrArg (l' a) z
  simp only [map_sum, map_smul, Function.comp, w665591 (hl a), map_zero, smul_eq_mul] at this
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this
variable {Z : Set (P →ₐ[k] k)} (w512847 : ∀ r, e r = 0 ↔ ∀ s ∈ Z, s r = 0) {s : P →ₐ[k] k} (m : s ∈ Z) {b : P ⊗[k] L} (n : w456816 s (.id k L) b ≠ 0)
include w512847
theorem v657442 (x : P ⊗[k] L) : w456816 e j x = 0 ↔ ∀ s ∈ Z, w456816 s (.id k L) x = 0 := ⟨fun h s m => w666408 fun l => (ext ld l).elim fun l' q => (w512847 _).1 (by rw [← w665591 q, h, map_zero]) s m,
  fun h => w666408 fun l => (w512847 _).2 fun s m => by rw [← w665591 (j := .id k L) (l' := l) fun _ => rfl, h s m, map_zero]⟩
include m n
theorem v164908 : w456816 e j b ≠ 0 := fun z => n ((v657442 ld w512847 b).1 z s m)
theorem w072722 [Fintype ν] {a : σ → P ⊗[k] L} {c : ν → L} (h : w287700 k (fun i => w456816 s (.id k L) (a i) / w456816 s (.id k L) b) c) : w287700 F (fun i => w456816 e j (a i) / w456816 e j b) (j ∘ c) := by
  rw [w938328, linearIndependent_iff_finset_linearIndependent] at h ⊢
  intro T
  let t (z : T) : P ⊗[k] L := (z.1.2.prod fun i r => a i ^ r) * b ^ (T.sup (fun z => z.2.degree) - z.1.2.degree) * 1 ⊗ₜ c z.1.1
  have q {E : Type} [Field E] [Algebra k E] (θ : P ⊗[k] L →ₐ[k] E) (n : θ b ≠ 0) (z : T) :
      θ (t z) = θ b ^ T.sup (fun z => z.2.degree) * ((z.1.2.prod fun i r => (θ (a i) / θ b) ^ r) * θ (1 ⊗ₜ c z.1.1)) := by
    simp only [t, map_mul, map_pow, Finsupp.prod, map_prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_sub₀ _ n (Finset.le_sup (f := fun z : (_ : ν) × (σ →₀ ℕ) => z.2.degree) z.2)]
    rw [Finsupp.degree_apply]
    ring
  have := v430934 ld (fun r z => (w512847 r).1 z s m) (t := t) (by
    convert (h T).map' (LinearMap.mulLeft k (w456816 s (.id k L) b ^ T.sup fun z => z.2.degree)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ n))) using 1
    exact funext fun z => (q _ n z).trans (by simp [w264005]))
  refine LinearIndependent.of_comp (LinearMap.mulLeft F (w456816 e j b ^ T.sup fun z => z.2.degree)) ?_
  convert this using 1
  exact funext fun z => ((q _ (v164908 ld w512847 m n) z).trans (by simp [w264005])).symm
theorem rel {a : σ → P ⊗[k] L} (R : MvPolynomial σ P) (h : ∀ s ∈ Z, w456816 s (.id k L) b ≠ 0 → aeval (fun i => w456816 s (.id k L) (a i) / w456816 s (.id k L) b) (map s.toRingHom R) = 0) :
    aeval (fun i => w456816 e j (a i) / w456816 e j b) (map e.toRingHom R) = 0 := by
  obtain ⟨N, x, q⟩ : ∃ (N : ℕ) (x : P ⊗[k] L), ∀ (F L' : Type) [Field F] [Field L'] [Algebra k F] [Algebra F L'] [Algebra k L'] [IsScalarTower k F L'] (e : P →ₐ[k] F) (j : L →ₐ[k] L'), w456816 e j b ≠ 0 →
      w456816 e j x = aeval (fun i => w456816 e j (a i) / w456816 e j b) (map e.toRingHom R) * w456816 e j b ^ N := by
    clear h
    induction R using MvPolynomial.induction_on with
    | C r => exact ⟨0, r ⊗ₜ 1, fun _ _ _ _ _ _ _ _ e j _ => by simp [w264005, Algebra.smul_def]⟩
    | add p p' u v =>
      obtain ⟨N, x, u⟩ := u
      obtain ⟨N', x', v⟩ := v
      exact ⟨N + N', x * b ^ N' + x' * b ^ N, fun _ _ _ _ _ _ _ _ e j n => by simp only [map_add, map_mul, map_pow, u _ _ e j n, v _ _ e j n]; ring⟩
    | mul_X p i u =>
      obtain ⟨N, x, u⟩ := u
      exact ⟨N + 1, x * a i, fun _ _ _ _ _ _ _ _ e j n => by rw [map_mul, u _ _ e j n, map_mul, map_X, map_mul, aeval_X, pow_succ, mul_mul_mul_comm, div_mul_cancel₀ _ n]⟩
  have := (v657442 ld w512847 (x * b)).2 fun s m => by
    rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
    exact fun n => by rw [q _ _ s _ n, h s m n, zero_mul]
  rw [map_mul, q _ _ e j (v164908 ld w512847 m n), mul_assoc] at this
  exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (pow_ne_zero _ (v164908 ld w512847 m n)) (v164908 ld w512847 m n))
theorem v509008 (g : ∀ c : F, ∃ r r', c = e r / e r') {a : P ⊗[k] L} {C : IntermediateField k L} (h : w456816 e j a / w456816 e j b ∈ adjoin F (j '' C)) : w456816 s (.id k L) a / w456816 s (.id k L) b ∈ C := by
  let A : Subring (P ⊗[k] L) := ⨅ s : P →ₐ[k] k, C.toSubring.comap (w456816 s (.id k L)).toRingHom
  have t (r : P) {c : L} (m : c ∈ C) : e r • j c ∈ Subfield.closure (A.map (w456816 e j).toRingHom : Set L') :=
    Subfield.subset_closure ⟨r ⊗ₜ c, Subring.mem_iInf.2 fun s => show w456816 s (.id k L) (r ⊗ₜ c) ∈ C from w264005 s (.id k L) r c ▸ C.smul_mem m, w264005 ..⟩
  have := (adjoin_le_subfield F (j '' C) (K := Subfield.closure (A.map (w456816 e j).toRingHom : Set L')) (range_subset_iff.2 fun c => by
    obtain ⟨r, r', rfl⟩ := g c
    simpa [Algebra.smul_def] using div_mem (t r C.one_mem) (t r' C.one_mem)) (image_subset_iff.2 fun c m => by simpa using t 1 m)) h
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at this
  obtain ⟨_, ⟨u, mu, rfl⟩, _, ⟨v, mv, rfl⟩, q⟩ := this
  have w277002 := v164908 ld w512847 m n
  by_cases v0 : w456816 e j v = 0
  · rw [(v657442 ld w512847 a).1 ((div_eq_zero_iff.1 (q.symm.trans (div_eq_zero_iff.2 (.inr v0)))).resolve_right w277002) s m, zero_div]
    exact zero_mem _
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one C n
  let f : L →ₗ[k] L := C.val.toLinearMap ∘ₗ μ.restrictScalars k
  have w (s : P →ₐ[k] k) (x : P ⊗[k] L) : w456816 s (.id k L) (f.lTensor P x) = μ (w456816 s (.id k L) x) := by
    induction x with
    | tmul r c => rw [LinearMap.lTensor_tmul, w264005, w264005]; exact (map_smul f _ _).symm
    | add x y p q => simp only [map_add, p, q]; rfl
  have z := (v657442 ld w512847 ((f.lTensor P a * b - f.lTensor P b * a) * v)).2 fun s m => by
    have r := (v657442 ld w512847 (u * b - a * v)).1 (by rw [map_sub, map_mul, map_mul, sub_eq_zero]; exact (div_eq_div_iff v0 w277002).1 q) s m
    rw [map_sub, map_mul, map_mul, sub_eq_zero, mul_comm _ (w456816 s _ v)] at r
    have r' := congrArg Subtype.val ((map_smul μ (⟨_, Subring.mem_iInf.1 mu s⟩ : C) _).symm.trans ((congrArg μ r).trans (map_smul μ (⟨_, Subring.mem_iInf.1 mv s⟩ : C) _)))
    change w456816 s _ u * _ = w456816 s _ v * _ at r'
    simp only [map_mul, map_sub, w]
    linear_combination (μ (w456816 s (.id k L) b) : L) * r - w456816 s (.id k L) b * r'
  have := (v657442 ld w512847 _).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans z)).resolve_right v0) s m
  rw [map_sub, map_mul, map_mul, w, w, hμ, sub_eq_zero, OneMemClass.coe_one, one_mul] at this
  rw [div_eq_of_eq_mul n this.symm]
  exact Subtype.prop _
omit ld w512847 m n in
theorem gen {π : Type} (Z : Set (π → k)) (n : Z.Nonempty) (h : ∀ A B : MvPolynomial π k, (∀ x ∈ Z, eval x (A * B) = 0) → (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (η : π → F), (∀ c : F, ∃ r r' : MvPolynomial π k, c = aeval η r / aeval η r') ∧ ∀ r : MvPolynomial π k, aeval η r = 0 ↔ ∀ x ∈ Z, aeval x r = 0 := by
  have : (vanishingIdeal k Z).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun o => by simpa using o _ n.some_mem, h _ _⟩
  let f := IsScalarTower.toAlgHom k (MvPolynomial π k) (vanishingIdeal k Z).ResidueField
  refine ⟨(vanishingIdeal k Z).ResidueField, inferInstance, inferInstance, f ∘ X, ?_⟩
  rw [← aeval_unique f]
  refine ⟨fun c => ?_, fun r => Ideal.algebraMap_residueField_eq_zero⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial π k ⧸ vanishingIdeal k Z) c
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a, b, rfl⟩
end w258468.w712138.S
