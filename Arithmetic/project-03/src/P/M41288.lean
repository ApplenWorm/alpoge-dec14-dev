module
public import P.M96168
public import P.M23781

@[expose] public section

noncomputable section
namespace w439130.w843312
namespace w867230

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w718093 (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem w437477 {O : ValuationSubring K} {π : K} (hO : w358831 k K O)
    (hπ : v022011 K O π) : Transcendental k π := by
  intro halg
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hinv : π⁻¹ ∈ O := Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨π, hπ.1⟩) halg
  have hlt : O.valuation 1 < 1 :=
    (hπ.2.2 1 O.one_mem).2 ⟨π⁻¹, hinv, (mul_inv_cancel₀ hπ.2.1).symm⟩
  rw [map_one] at hlt
  exact lt_irrefl _ hlt

theorem w355651 {t u : K}
    (h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t) :
    KaehlerDifferential.D k K u = w189505 k K t u • KaehlerDifferential.D k K t := by
  simp only [w189505, h, ↓reduceDIte]
  exact h.choose_spec

theorem w673628 (b : Module.Basis Unit K Ω[K⁄k]) (w : Ω[K⁄k]) : w = b.repr w () • b () := by
  conv_lhs => rw [← b.sum_repr w]
  simp

end w867230

open w867230 in
theorem w643144 : w867230 := by
  intro hderiv k K _ _ _ _ t ht hfin O π hO hπ s
  have w592256 := w718093 t ht hfin
  obtain ⟨w320200, hbt⟩ := w330185.v059528 w592256 t ht
  obtain ⟨w889891, w398812⟩ := w330185.v059528 w592256 π (w437477 hO hπ)
  have hdt : KaehlerDifferential.D k K t ≠ 0 := hbt ▸ w320200.ne_zero ()
  have w165953 : KaehlerDifferential.D k K π ≠ 0 := w398812 ▸ w889891.ne_zero ()
  have hq : KaehlerDifferential.D k K π = w189505 k K t π • KaehlerDifferential.D k K t :=
    w355651 ⟨w320200.repr _ (), hbt ▸ w673628 w320200 _⟩
  have w190203 : w189505 k K t π ≠ 0 := by
    intro h
    rw [h, zero_smul] at hq
    exact w165953 hq
  have hu : ∀ u : K, KaehlerDifferential.D k K u = w189505 k K π u • KaehlerDifferential.D k K π :=
    fun u => w355651 ⟨w889891.repr _ (), w398812 ▸ w673628 w889891 _⟩
  have key : ∀ w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u},
      ∃ r ∈ O, w = r • KaehlerDifferential.D k K π := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, u, hu', rfl⟩ := hw
      exact ⟨c * w189505 k K π u, mul_mem hc (hderiv k K t ht hfin O π hO hπ u hu'),
        by rw [hu u, smul_smul]⟩
    | zero => exact ⟨0, O.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k K a * b, mul_mem (hO a) hb, by rw [algebra_compatible_smul K a, smul_smul]⟩
  constructor
  · intro hreg
    obtain ⟨r, hr, hsr⟩ := key _ hreg
    rw [hq, smul_smul] at hsr
    rw [smul_left_injective K hdt hsr, mul_div_cancel_right₀ _ w190203]
    exact hr
  · intro h
    refine Submodule.subset_span ⟨s / w189505 k K t π, h, π, hπ.1, ?_⟩
    rw [hq, smul_smul, div_mul_cancel₀ _ w190203]

end w439130.w843312
