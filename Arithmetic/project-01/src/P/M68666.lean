import Mathlib

set_option autoImplicit false
namespace w803620.w695254
open IntermediateField
section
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
theorem up (D : Derivation k K K) : ∃ D' : Derivation k L L, ∀ x, D' (algebraMap K L x) = algebraMap K L (D x) :=
  (ext ((Algebra.linearMap K L).compDer D) (y := Empty.elim) algebraicIndependent_empty_type 0).imp fun _ h => h.1

variable (K) in
theorem v709014 (ω : Ω[L⁄k]) (h : ∀ δ : Derivation k L L, (∀ f, δ (algebraMap K L f) ∈ Set.range (algebraMap K L)) →
    δ.liftKaehlerDifferential ω = 0) : ω = 0 := by
  have h1 : KaehlerDifferential.map k K L L ω = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff L]
    intro φ
    let δ : Derivation k L L := (LinearMap.compDer φ (KaehlerDifferential.D K L)).restrictScalars k
    have e : δ.liftKaehlerDifferential = φ ∘ₗ KaehlerDifferential.map k K L L :=
      Derivation.liftKaehlerDifferential_unique _ _ (by ext x; simp [δ])
    have h2 := h δ fun f => ⟨0, by simp [δ]⟩
    rwa [e] at h2
  obtain ⟨η, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map k K L ω).1 h1
  let b := Module.Free.chooseBasis K Ω[K⁄k]
  have h0 : η = 0 := by
    refine (b.baseChange L).ext_elem fun m => ?_
    obtain ⟨δ, hδ⟩ := up (L := L) (LinearMap.compDer (b.coord m) (KaehlerDifferential.D k K))
    have e1 : (δ.liftKaehlerDifferential.restrictScalars K) ∘ₗ KaehlerDifferential.map k k K L =
        Algebra.linearMap K L ∘ₗ b.coord m :=
      Derivation.liftKaehlerDifferential_unique _ _ (by ext x; simp [hδ])
    have e2 : ∀ ζ, δ.liftKaehlerDifferential (KaehlerDifferential.mapBaseChange k K L ζ) = (b.baseChange L).repr ζ m := by
      intro ζ
      induction ζ with
      | tmul x w =>
        have w694113 : δ.liftKaehlerDifferential (KaehlerDifferential.map k k K L w) = algebraMap K L (b.repr w m) :=
          LinearMap.congr_fun e1 w
        rw [KaehlerDifferential.mapBaseChange_tmul, map_smul, w694113, Module.Basis.baseChange_repr_tmul, smul_eq_mul,
          Algebra.smul_def, mul_comm]
      | add x y p q => simp only [map_add, p, q, Finsupp.add_apply]
    rw [← e2, h δ fun f => ⟨_, (hδ f).symm⟩]
    simp
  rw [h0, map_zero]

variable (K) in
theorem v237384 [Fintype ι] {x : ι → L} (hx : AlgebraicIndependent k x) : Submodule.span L (Set.range
    fun δ : {δ : Derivation k L L // ∀ f, δ (algebraMap K L f) ∈ Set.range (algebraMap K L)} => fun i => δ.1 (x i)) = ⊤ := by
  classical
  by_contra n
  obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
  have e : ∀ δ : Derivation k L L, δ.liftKaehlerDifferential
      (∑ i, f (fun j => if i = j then 1 else 0) • KaehlerDifferential.D k L (x i)) = f fun i => δ (x i) := by
    intro δ
    rw [LinearMap.pi_apply_eq_sum_univ f fun i => δ (x i), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, smul_eq_mul, mul_comm]
  have h0 := v709014 K _ fun δ hδ => (e δ).trans (hf (Submodule.subset_span ⟨⟨δ, hδ⟩, rfl⟩))
  refine w085608 (LinearMap.ext fun w => ?_)
  obtain ⟨Δ, -, hΔ⟩ := ext (0 : Derivation k k L) hx w
  have h1 := e Δ
  rw [h0, map_zero, funext hΔ] at h1
  exact h1.symm
end

variable {L σ τ : Type} [Field L] [Fintype σ] [DecidableEq σ] [Fintype τ]

omit [Fintype τ] in
theorem v281232 {T : Type} (r : τ → σ → L) (s : T → σ → L) (hr : LinearIndependent L r)
    (hs : Submodule.span L (Set.range s) = ⊤) : ∃ (ρ : Type) (_ : Fintype ρ) (c : ρ → T) (e : σ ≃ τ ⊕ ρ),
      (Matrix.of fun a => Sum.elim r (s ∘ c) (e a)).det ≠ 0 := by
  have h1 : LinearIndepOn L (Sum.elim r s) (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hr
  let b := h1.extend (Set.subset_univ _)
  let ρ := {t : T // Sum.inr t ∈ b}
  let g : τ ⊕ ρ → τ ⊕ T := Sum.map id Subtype.val
  have gi : Function.Injective g := Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩
  have w779923 : Set.range g = b := by
    ext p
    constructor
    · rintro ⟨a | t, rfl⟩
      · exact h1.subset_extend _ ⟨a, rfl⟩
      · exact t.2
    · intro hp
      rcases p with a | t
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr ⟨t, hp⟩, rfl⟩
  have ge : Sum.elim r s ∘ g = Sum.elim r (s ∘ Subtype.val) := by
    funext p
    rcases p with a | t <;> rfl
  have li : LinearIndependent L (Sum.elim r s ∘ g) := by
    rw [← linearIndepOn_range_iff gi, w779923]
    exact h1.linearIndepOn_extend _
  have sp : ⊤ ≤ Submodule.span L (Set.range (Sum.elim r s ∘ g)) := by
    rw [Set.range_comp, w779923, ← hs, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact h1.image_subset_span_image_extend _ ⟨Sum.inr t, trivial, rfl⟩
  let e : σ ≃ τ ⊕ ρ := (Pi.basisFun L σ).indexEquiv (Module.Basis.mk li sp)
  have : Finite (τ ⊕ ρ) := Finite.of_equiv _ e
  have : Finite ρ := Finite.of_injective (Sum.inr : ρ → τ ⊕ ρ) Sum.inr_injective
  refine ⟨ρ, Fintype.ofFinite ρ, Subtype.val, e, ?_⟩
  rw [ge] at li
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero

theorem w940860 [DecidableEq τ] {ρ : Type} [Fintype ρ] (e : σ ≃ τ ⊕ ρ) (R R' : τ → σ → L) (S : ρ → σ → L) (J : Matrix τ τ L)
    (C : ρ → τ → L) (O : ValuationSubring L) (h : ∀ a i, R a i = ∑ a', J a a' * R' a' i) (h1 : ∀ a i, R' a i ∈ O)
    (h2 : ∀ b i, S b i - ∑ a', C b a' * R' a' i ∈ O) :
    ∃ t ∈ O, (Matrix.of fun a => Sum.elim R S (e a)).det = J.det * t := by
  classical
  let A' : Matrix (τ ⊕ ρ) (τ ⊕ ρ) L :=
    Matrix.of fun p q => Sum.elim R' (fun b i => S b i - ∑ a', C b a' * R' a' i) p (e.symm q)
  have e1 : (Matrix.of fun a => Sum.elim R S (e a)) = (Matrix.fromBlocks J 0 (Matrix.of C) 1 * A').submatrix e e := by
    ext a i
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases e a with p | p
    · simp [A', h]
    · simp [A', Matrix.one_apply]
  refine ⟨A'.det, ?_, ?_⟩
  · rw [Matrix.det_apply']
    refine sum_mem fun g _ => mul_mem (intCast_mem O _) (prod_mem fun q _ => ?_)
    rcases g q with p | p
    · exact h1 p _
    · exact h2 p _
  · rw [e1, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

end w803620.w695254
