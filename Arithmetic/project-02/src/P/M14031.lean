import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w367293

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w193802 (m : ℕ) (a : K) (ω : Ω[K⁄F]) :
    w285463.v440608 F m (a • ω) = a ^ m • w285463.v440608 F m ω := by
  unfold w285463.v440608
  have h := MultilinearMap.map_smul_univ (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F]))
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem w500369 (A : Set K) (ω : Ω[K⁄F]) (h : ω ∈ w285463.w334086 F A) :
    w285463.v440608 F 1 ω ∈ w285463.w108540 F 1 A := by
  let L := (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => Ω[K⁄F]) 0).symm
  have hL : ∀ x, L x = w285463.v440608 F 1 x := fun x =>
    PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1)) x
  rw [← hL]
  refine Submodule.span_induction (p := fun x _ => L x ∈ w285463.w108540 F 1 A)
    ?_ ?_ ?_ ?_ h
  · rintro x ⟨c, hc, u, hu, rfl⟩
    rw [map_smul, hL]
    exact Submodule.subset_span ⟨c, hc, fun _ => u, fun _ => hu, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [← algebraMap_smul K r x, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ r hx

end w367293

theorem w367293 : w069995 := by
  intro w537204 F _ _ C t ht
  obtain ⟨w313712, e, he⟩ := w537204.w345368 F C
  have hsep := w537204.w346957 F C.field w313712
  have : FiniteDimensional F⟮t⟯ C.field := hsep.1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  have hst : w903725 F t := ⟨ht, inferInstance⟩
  have hb := hsep.2.2 t hst
  let E : C.field ≃ₗ[C.field] Ω[C.field⁄F] :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton C.field _ (D F _ t)) hb
  let d : Derivation F C.field C.field :=
    (E.symm : Ω[C.field⁄F] →ₗ[C.field] C.field).compDer (D F _)
  have hd : ∀ u, d u • D F _ t = D F _ u := fun u => E.apply_symm_apply (D F _ u)
  have w557215 : ∀ P : Set C.field → Prop,
      (∀ x : C.X, P (w461946 x)) ↔
        ∀ W : ValuationSubring C.field, w285463.Over F W → P W := by
    intro P
    constructor
    · intro h W hW
      have h1 := he (e.symm ⟨W, hW⟩)
      rw [e.apply_symm_apply] at h1
      replace h1 := h1.1
      have h2 := h (e.symm ⟨W, hW⟩)
      rw [← h1] at h2
      exact h2
    · intro h x
      have h1 := h (e x).1 (e x).2
      rw [← (he x).1]
      exact h1
  have hloc : ∀ W : ValuationSubring C.field, w285463.Over F W →
      ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
      s • v440608 F m (D F _ z) ∈ w108540 F m (W : Set C.field) ↔ s ∈ W := by
    intro W hW
    obtain ⟨⟨hA, hB, hcov⟩, -⟩ := w537204.standard F C.field w313712 t ht
    have key : ∀ A : Subalgebra F C.field, w967832 A → (A : Set C.field) ⊆ W →
        ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
          s • v440608 F m (D F _ z) ∈ w108540 F m (W : Set C.field) ↔ s ∈ W := by
      intro A hA' w456188
      obtain ⟨z, w338755, hzs, hz⟩ := w537204.w290114 F C.field w313712 A W hA' w456188
      refine ⟨z, w456188 w338755, ?_, hz⟩
      intro h0
      have w333658 : D F _ z = 0 := by rw [← hd z, h0, zero_smul]
      have hbz := (hsep.2.2 z hzs).1
      have : (1 : C.field) = 0 := hbz (by simp [w333658])
      exact one_ne_zero this
    rcases hcov W hW with h | h
    · exact key _ hA h
    · exact key _ hB h
  have w618899 : ∀ W : ValuationSubring C.field, w285463.Over F W → ∀ (m : ℕ) (φ : C.field),
      φ • v440608 F m (D F _ t) ∈ w108540 F m (W : Set C.field) ↔
        ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ m := by
    intro W hW m φ
    constructor
    · intro h
      obtain ⟨z, w925840, w441784, hiff⟩ := hloc W hW
      have hm : d z ^ m ≠ 0 := pow_ne_zero _ w441784
      have heq : φ • v440608 F m (D F _ t) = (φ / d z ^ m) • v440608 F m (D F _ z) := by
        rw [← hd z, w367293.w193802, smul_smul, div_mul_cancel₀ _ hm]
      rw [heq] at h
      exact ⟨z, w925840, φ / d z ^ m, (hiff m _).1 h, (div_mul_cancel₀ _ hm).symm⟩
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [mul_smul, ← w367293.w193802, hd z]
      exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
  have hinj : ∀ m : ℕ, Function.Injective fun s : C.field => s • v440608 F m (D F _ t) :=
    fun m => (w537204.powers F C.field w313712 t m hst).1.1
  refine ⟨d, ?_, fun u => (hd u).symm, ?_, ?_, ?_⟩
  · apply hb.1
    show d t • D F _ t = (1 : C.field) • D F _ t
    rw [hd t, one_smul]
  · intro m φ
    simp only [w285463.w112251, Submodule.mem_iInf, Set.mem_empty_iff_false,
      not_false_eq_true, forall_const]
    rw [w557215 (fun A => φ • v440608 F m (D F _ t) ∈ w108540 F m A)]
    exact forall₂_congr fun W hW => w618899 W hW m φ
  · intro φ
    simp only [w285463.w382262, Submodule.mem_iInf]
    rw [w557215 (fun A => φ • D F _ t ∈ w334086 F A)]
    refine forall₂_congr fun W hW => ⟨fun h => ?_, ?_⟩
    · have h1 := w367293.w500369 _ _ h
      rw [w367293.w193802, pow_one] at h1
      exact (w618899 W hW 1 φ).1 h1
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [pow_one, mul_smul, hd z]
      exact Submodule.subset_span ⟨c, hc, z, hz, rfl⟩
  · intro m φ v w463900 W hW
    obtain ⟨c, hc, u, hu⟩ := w463900 W hW
    refine ⟨c, hc, u, ?_⟩
    rw [← hd u, smul_smul, w367293.w193802, smul_smul] at hu
    rw [hinj m hu, div_eq_mul_inv, mul_comm (d u)]

end w439130.w893729.Scheme
