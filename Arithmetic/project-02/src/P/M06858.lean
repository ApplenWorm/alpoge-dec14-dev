import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w829033

theorem w973772 {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (D : Derivation k L L) (y : L) (h : D y = 1) : Transcendental k y := by
  intro halg
  have hirr := minpoly.irreducible halg.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y
    (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  rw [← hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

end w829033

theorem w829033 : w698691 := by
  intro cl sk w463283
  intro E K₁ _ _ _ _ hff K _ _ _ _ _ _ _ _ X d hadj hx hd F _ _ n C σ m φ t hm ht hC w749115
  intro Y q p i hY hi hp
  have : IsAlgClosed w687479 := w030724.w026728 (k := w687479) (F := K)
  obtain ⟨t', ht'⟩ := hC _ hY
  have hYX : Y.D = Y.D X.x • X.D := cl.w302471 w687479 K X.D Y.D X.x X.hD
  have hdt : d t = 1 := by
    apply (algebraMap K₁ K).injective
    rw [← hd, ht, X.hD, map_one]
  have h1 : Y.D X.x * algebraMap K₁ K (d t') = 1 := by
    have := congrArg (fun D : Derivation w687479 K K => D Y.x) hYX
    simp only [Derivation.smul_apply, smul_eq_mul] at this
    rw [← hd, ht', ← this, Y.hD]
  have w873171 : d t' ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  set ψ : K₁ := (d t')⁻¹ with hψ
  have w404947 : algebraMap K₁ K ψ = Y.D X.x := by
    rw [hψ, map_inv₀]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hd' : ∀ a, Y.D (algebraMap K₁ K a) = algebraMap K₁ K ((ψ • d) a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, w404947, ← hd]
    conv_lhs => rw [hYX]
    rfl
  have w108896 : Y.x ∈ Set.range (algebraMap K₁ K) := ⟨t', ht'⟩
  have w592256 : Transcendental E t' := by
    have h := w829033.w973772 Y.D Y.x Y.hD
    rw [← ht'] at h
    exact (transcendental_algebraMap_iff (algebraMap K₁ K).injective).mp
      (Transcendental.of_tower_top E (L := w687479) h)
  have hp' : Polynomial.aeval (IntermediateField.AdjoinSimple.gen w687479 Y.x) p =
      Algebra.trace w687479⟮Y.x⟯ K
        ((algebraMap K₁ K (φ * ψ ^ m) * Polynomial.aeval Y.x q ^ m) ^ i) := by
    rw [hp]
    congr 2
    rw [RingHom.map_mul, RingHom.map_pow, w404947]
    ring
  have hT := w463283 E K₁ hff K Y (ψ • d) hadj w108896 hd' σ m i (φ * ψ ^ m) t' q p hm hi ht' hp'
  have hD : KaehlerDifferential.D E K₁ t = ψ • KaehlerDifferential.D E K₁ t' := by
    obtain ⟨-, ⟨s, hs⟩, hbij⟩ := sk.w346957 E K₁ hff.1
    obtain ⟨a, ha⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t)
    obtain ⟨b, hb⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t')
    beta_reduce at ha hb
    have w986238 := congrArg d.liftKaehlerDifferential ha
    have w779527 := congrArg d.liftKaehlerDifferential hb
    simp only [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at w986238 w779527
    have w055743 : b ≠ 0 := by intro h0; rw [h0, zero_mul] at w779527; exact w873171 w779527.symm
    have w827914 : a = (d s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (w986238.trans hdt)
    rw [← ha, ← hb, smul_smul]
    congr 1
    rw [w827914, hψ, ← w779527, mul_inv, mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ w055743, mul_one]
  have w006444 := sk.w110899 E K₁ hff (σ.comp (algebraMap E w687479)) m t' t φ ψ (by omega) w592256 hD
  rw [w006444] at w749115
  exact hT.trans w749115

end w439130.w893729.Scheme
