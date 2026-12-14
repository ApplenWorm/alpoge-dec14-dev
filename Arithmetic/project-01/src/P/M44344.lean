import Mathlib

namespace w341306.w029086
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k K L ι : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
open MvPolynomial TrivSqZeroExt in
theorem w585816 (δ : Derivation k K L) {y : ι → L} (h : IsTranscendenceBasis K y) (w : ι → L) :
    ∃ D : Derivation k L L, (∀ a, D (algebraMap K L a) = δ a) ∧ ∀ i, D (y i) = w i := by
  let R := Algebra.adjoin K (Set.range y)
  have := h.isAlgebraic_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : Algebra.FormallyEtale R (adjoin K (Set.range y)) := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale (adjoin K (Set.range y)) L := .of_isSeparable _ _
  have : Algebra.FormallyEtale R L := .comp R (adjoin K (Set.range y)) L
  let c : K →+* TrivSqZeroExt L L := ⟨⟨⟨fun a => inl (algebraMap K L a) + inr (δ a), by simp⟩, fun a b => by ext <;> simp [Algebra.smul_def, mul_comm, algebraMap_eq_inl]⟩, by simp,
    fun a b => by ext <;> simp⟩
  let φ := eval₂Hom c fun i => inl (y i) + inr (w i)
  let _ : Algebra R (TrivSqZeroExt L L) := (φ.comp h.1.aevalEquiv.symm.toRingEquiv.toRingHom).toAlgebra
  have e : ∀ P, algebraMap R (TrivSqZeroExt L L) (h.1.aevalEquiv P) = φ P := fun P => congrArg φ (h.1.aevalEquiv.symm_apply_apply P)
  let g : TrivSqZeroExt L L →ₐ[R] L := ⟨(fstHom L L L).toRingHom, fun r => by
    obtain ⟨P, rfl⟩ := h.1.aevalEquiv.surjective r
    rw [e, h.1.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun (ringHom_ext (fun a => by simp [φ, c]) fun i => by simp [φ] :
      (fstHom L L L).toRingHom.comp φ = (aeval y : MvPolynomial ι K →ₐ[K] L).toRingHom) P⟩
  obtain ⟨ψ, f, u⟩ : ∃ ψ : L →+* TrivSqZeroExt L L, (∀ x, (ψ x).fst = x) ∧ ∀ P, ψ (aeval y P) = φ P :=
    ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R L) g (fun x => ⟨inl x, rfl⟩) ⟨2, kerIdeal_sq L L⟩,
      Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R L) g _ _, fun P => by rw [← e, ← h.1.algebraMap_aevalEquiv]; exact AlgHom.commutes _ _⟩
  have v : ∀ a, (ψ (algebraMap K L a)).snd = δ a := fun a => by rw [← aeval_C y, u]; simp [φ, c]
  have m : ∀ a b, (ψ (a * b)).snd = a * (ψ b).snd + b * (ψ a).snd := fun a b => by
    rw [map_mul, snd_mul, f, f, op_smul_eq_smul]
    rfl
  exact ⟨.mk' ⟨⟨fun x => (ψ x).snd, fun a b => by rw [map_add, snd_add]⟩, fun a b => by
    simp only [Algebra.smul_def, m, IsScalarTower.algebraMap_apply k K L, v, δ.map_algebraMap, mul_zero, add_zero, RingHom.id_apply]⟩ m, v,
    fun i => by show (ψ (y i)).snd = _; rw [← aeval_X (R := K) y, u]; simp [φ]⟩
theorem ext (δ : Derivation k K L) {y : ι → L} (h : AlgebraicIndependent K y) (w : ι → L) :
    ∃ D : Derivation k L L, (∀ a, D (algebraMap K L a) = δ a) ∧ ∀ i, D (y i) = w i := by
  obtain ⟨t, s, b⟩ := exists_isTranscendenceBasis_superset h.to_subtype_range
  obtain ⟨D, p, q⟩ := w585816 δ b fun x => Function.extend y w 0 x
  exact ⟨D, p, fun i => (q ⟨_, s ⟨i, rfl⟩⟩).trans (h.injective.extend_apply _ _ i)⟩
open Polynomial in
omit [IsScalarTower k K L] in
theorem w684590 (D : Derivation k K L) {S : Set K} (h : ∀ s ∈ S, D s = 0) {t : K} (a : IsAlgebraic (adjoin k S) t) : D t = 0 := by
  let A := Algebra.adjoin k S
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k _).injective
  let D' : Derivation A K L := .mk' ⟨D.toLinearMap.toAddHom, fun c x => by
    show D (c.1 * x) = c.1 • D x
    rw [D.leibniz, show D c = 0 from Derivation.eqOn_adjoin (D1 := D) (D2 := 0) h c.2, smul_zero, add_zero]⟩ D.leibniz
  refine by_contra fun n => (transcendental_iff.2 fun p z => ?_ : Transcendental A t) (isAlgebraic_adjoin_iff.1 a)
  induction e : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    have o : p.natDegree = 0 := by_contra fun o => o (derivative_eq_zero.1 (ih _ (e ▸ natDegree_derivative_lt o) _
      ((smul_eq_zero.1 ((D'.map_aeval p t).symm.trans (by rw [z, map_zero]))).resolve_right n) rfl))
    rw [eq_C_of_natDegree_eq_zero o] at z ⊢
    rw [aeval_C, FaithfulSMul.algebraMap_eq_zero_iff] at z
    rw [z, C_0]
theorem v784864 {S : Set L} {y : L} (h : ∀ D : Derivation k L L, (∀ s ∈ S, D s = 0) → D y = 0) : IsAlgebraic (adjoin k S) y := by_contra fun n =>
  let ⟨D, p, q⟩ := ext (0 : Derivation k (adjoin k S) L) ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => y)).2 n) 1
  one_ne_zero ((q ()).symm.trans (h D fun s m => p ⟨s, subset_adjoin k S m⟩))
theorem v757872 {p : ℕ} {τ : Fin p → L} (h : AlgebraicIndependent k τ) : ∃ δ : Fin p → Derivation k L L, ∀ a b, δ a (τ b) = if a = b then 1 else 0 := by
  choose δ _ e using fun a => ext (0 : Derivation k k L) h fun b => if a = b then 1 else 0
  exact ⟨δ, e⟩
theorem up (D : Derivation k K K) : ∃ D' : Derivation k L L, ∀ x, D' (algebraMap K L x) = algebraMap K L (D x) :=
  (ext ((Algebra.linearMap K L).compDer D) (y := Empty.elim) algebraicIndependent_empty_type 0).imp fun _ h => h.1
theorem v078602 {p : ℕ} {τ : Fin p → K} {δ : Fin p → Derivation k K K} (b : IsTranscendenceBasis k τ) (h : ∀ a b, δ a (τ b) = if a = b then 1 else 0) (D : Derivation k L L) (x : K) :
    D (algebraMap K L x) = ∑ a, algebraMap K L (δ a x) * D (algebraMap K L (τ a)) := by
  have e : ∀ x, (D.compAlgebraMap K - ∑ a, D (algebraMap K L (τ a)) • (Algebra.linearMap K L).compDer (δ a)) x =
      D (algebraMap K L x) - ∑ a, algebraMap K L (δ a x) * D (algebraMap K L (τ a)) := fun x => by
    rw [Derivation.sub_apply]
    exact congrArg _ ((congrFun (map_sum (Derivation.coeFnAddMonoidHom : Derivation k K L →+ K → L) _ _) x).trans ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)))
  refine sub_eq_zero.1 ((e x).symm.trans (w684590 _ (Set.forall_mem_range.2 fun a => ?_) (b.isAlgebraic_field.1 x)))
  simp [e, h]
end w341306.w029086
