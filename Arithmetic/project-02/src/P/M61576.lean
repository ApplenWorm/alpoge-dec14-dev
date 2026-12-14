import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w249073

open Module IntermediateField Polynomial KaehlerDifferential TensorProduct
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem v977736 {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin k {t}) k⟮t⟯ K
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  rw [← hb.cardinalMk_eq_trdeg]
  simp

theorem w218699 {t : K} (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.EssFiniteType k K := by
  have : Algebra.EssFiniteType k k⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr ⟨{t}, by simp⟩
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_finiteType _ _
  exact Algebra.EssFiniteType.comp k k⟮t⟯ K

theorem w870289 [Algebra.EssFiniteType k K] (w592256 : Algebra.trdeg k K = 1)
    {φ : K} (hφ : Transcendental k φ) : FiniteDimensional k⟮φ⟯ K := by
  have hi : AlgebraicIndependent k (fun _ : Unit => φ) :=
    algebraicIndependent_unique_type_iff.mpr hφ
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [w592256]; simp)
  have halg := hb.isAlgebraic_field
  rw [Set.range_const] at halg
  have : Algebra.EssFiniteType k⟮φ⟯ K := Algebra.EssFiniteType.of_comp k k⟮φ⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

def w956202 {t : K} (ht : Transcendental k t) :
    Derivation k (Algebra.adjoin k {t}) (Algebra.adjoin k {t}) :=
  let e := Polynomial.algEquivOfTranscendental k t ht
  Derivation.mk' (e.toLinearMap ∘ₗ
    (Polynomial.derivative' : Derivation k k[X] k[X]).toLinearMap ∘ₗ e.symm.toLinearMap)
    (fun a b => by
      change e (derivative' (e.symm (a * b))) = a • e (derivative' (e.symm b)) +
        b • e (derivative' (e.symm a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])

theorem w627849 {t : K} (ht : Transcendental k t) :
    w956202 ht ⟨t, Algebra.self_mem_adjoin_singleton k t⟩ = 1 := by
  have h : (Polynomial.algEquivOfTranscendental k t ht) Polynomial.X =
      ⟨t, Algebra.self_mem_adjoin_singleton k t⟩ :=
    Polynomial.algEquivOfTranscendental_apply_X ..
  have hX : (derivative' : Derivation k k[X] k[X]) Polynomial.X = 1 := by simp
  change (Polynomial.algEquivOfTranscendental k t ht) (derivative'
    ((Polynomial.algEquivOfTranscendental k t ht).symm ⟨t, _⟩)) = 1
  rw [← h, AlgEquiv.symm_apply_apply, hX, map_one]

theorem w669664 {t : K} (ht : Transcendental k t) :
    D k k⟮t⟯ (AdjoinSimple.gen k t) ≠ 0 := by
  set S := Algebra.adjoin k {t}
  let t' : S := ⟨t, Algebra.self_mem_adjoin_singleton k t⟩
  have : IsLocalizedModule (nonZeroDivisors S) (map k k S k⟮t⟯) :=
    isLocalizedModule_map k S k⟮t⟯ (nonZeroDivisors S)
  intro h
  have h' : map k k S k⟮t⟯ (D k S t') = map k k S k⟮t⟯ 0 := by
    rw [map_D, map_zero, IntermediateField.algebraAdjoinAdjoin.algebraMap_eq_gen_self]
    exact h
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors S) h'
  simp only [Submonoid.smul_def] at hc
  have h2 := congrArg (w956202 ht).liftKaehlerDifferential hc
  rw [map_smul, map_smul, Derivation.liftKaehlerDifferential_comp_D, w627849, map_zero,
    smul_zero] at h2
  exact nonZeroDivisors.coe_ne_zero c (by simpa using h2)

theorem v361618 (t : K) (l : k⟮t⟯) : D k K (l : K) ∈ Submodule.span K {D k K t} := by
  let F : IntermediateField k K :=
    { carrier := {x | D k K x ∈ Submodule.span K {D k K t}}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
        exact add_mem (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact add_mem ha hb
      zero_mem' := by simp
      algebraMap_mem' := fun c => by simp
      inv_mem' := fun x hx => by
        simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv] at *
        exact Submodule.smul_mem _ _ hx }
  have hle : k⟮t⟯ ≤ F :=
    IntermediateField.adjoin_simple_le_iff.mpr (Submodule.subset_span rfl)
  exact hle l.2

theorem v809209 {t : K} (ht : w903725 k t) :
    Function.Bijective fun s : K => s • D k K t := by
  obtain ⟨w592256, hsep⟩ := ht
  have : Algebra.FormallyEtale k⟮t⟯ K := Algebra.FormallyEtale.of_isSeparable k⟮t⟯ K
  let eqv := tensorKaehlerEquivOfFormallyEtale k k⟮t⟯ K
  have hgen : algebraMap k⟮t⟯ K (AdjoinSimple.gen k t) = t := AdjoinSimple.algebraMap_gen k t
  have w713276 : D k K t ≠ 0 := by
    intro h0
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k⟮t⟯ Ω[k⟮t⟯⁄k],
        φ (D k k⟮t⟯ (AdjoinSimple.gen k t)) ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact w669664 w592256 ((Module.forall_dual_apply_eq_zero_iff k⟮t⟯ _).mp hc)
    have h1 : eqv.symm (D k K t) = (1 : K) ⊗ₜ D k k⟮t⟯ (AdjoinSimple.gen k t) := by
      have h := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k k⟮t⟯ K
        (AdjoinSimple.gen k t)
      rw [hgen] at h
      exact h
    have h2 : φ.baseChange K (eqv.symm (D k K t)) ≠ 0 := by
      rw [h1]
      simpa using hφ
    exact h2 (by rw [h0]; simp)
  constructor
  · intro a b hab
    have h3 : (a - b) • D k K t = 0 := by
      simp only at hab
      rw [sub_smul, hab, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h w713276
  · intro ω
    have hω : ω ∈ Submodule.span K {D k K t} := by
      obtain ⟨x, rfl⟩ := eqv.surjective ω
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul]
        refine Submodule.smul_mem _ _ ?_
        have hb : b ∈ Submodule.span k⟮t⟯ (Set.range (D k k⟮t⟯)) := by
          rw [span_range_derivation]
          trivial
        induction hb using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨l, rfl⟩ := hx
          rw [map_D]
          exact v361618 t l
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add]
          exact add_mem hx hy
        | smul c x _ hx =>
          rw [map_smul, algebra_compatible_smul K c]
          exact Submodule.smul_mem _ _ hx
      | add x y hx hy =>
        rw [map_add]
        exact add_mem hx hy
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hω
    exact ⟨s, hs⟩

end w249073

theorem w249073 : w878989 := by
  intro _ k K _ _ _ _ hK
  obtain ⟨t, ht, hfin⟩ := hK
  have w592256 := w249073.v977736 ht hfin
  have := w249073.w218699 hfin
  refine ⟨fun φ hφ => w249073.w870289 w592256 hφ, ?_,
    fun t ht => w249073.v809209 ht⟩
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hcard : Cardinal.mk s = 1 := by rw [hs.cardinalMk_eq_trdeg, w592256]
  obtain ⟨a, ha'⟩ : ∃ a, (s : Set K) = {a} := by
    rw [Cardinal.eq_one_iff_unique] at hcard
    obtain ⟨h1, ⟨⟨a, ha⟩⟩⟩ := hcard
    exact ⟨a, Set.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb =>
      congrArg Subtype.val (Subsingleton.elim (⟨b, hb⟩ : s) ⟨a, ha⟩)⟩⟩
  have hmem : a ∈ (s : Set K) := by rw [ha']; rfl
  rw [ha'] at hsep
  exact ⟨a, hs.1.transcendental ⟨a, hmem⟩, hsep⟩

end w439130.w285463
