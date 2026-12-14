import P.M93984
import P.M11245
import P.M52595

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace w675311.B

theorem w444335.v779970 {E : Type} [Field E] {M : ℕ} (P : Ideal (v288669 M E)) [P.IsPrime] (l : Fin M) (h : X l ∉ P) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (x : Fin M → R), x l = 1 ∧ IntermediateField.adjoin E (Set.range x) = ⊤ ∧
      ∀ (f : v288669 M E) (m : ℕ), f.IsHomogeneous m → (f ∈ P ↔ aeval x f = 0) := by
  let K := FractionRing (v288669 M E ⧸ P)
  let π : v288669 M E →ₐ[E] K := (IsScalarTower.toAlgHom E (v288669 M E ⧸ P) K).comp (Ideal.Quotient.mkₐ E P)
  have hπ : ∀ f, π f = 0 ↔ f ∈ P := fun f =>
    (map_eq_zero_iff _ (IsFractionRing.injective (v288669 M E ⧸ P) K)).trans Ideal.Quotient.eq_zero_iff_mem
  have hl : π (X l) ≠ 0 := fun q => h ((hπ _).1 q)
  let ξ : Fin M → K := (π (X l))⁻¹ • fun i => π (X i)
  let R := IntermediateField.adjoin E (Set.range ξ)
  let x : Fin M → R := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  refine ⟨R, inferInstance, inferInstance, x, Subtype.ext (inv_mul_cancel₀ hl), IntermediateField.lift_injective R ?_,
    fun f m hf => ?_⟩
  · rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · have h4 : R.val.comp (aeval x) = aeval ξ := algHom_ext fun i => by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      rfl
    have h5 : π = aeval fun i => π (X i) := algHom_ext fun i => by rw [aeval_X]
    rw [← hπ, ← map_eq_zero_iff R.val R.val.injective, ← AlgHom.comp_apply, h4, aeval_def, w638817.v563462 _ _ _ hf,
      ← aeval_def, ← h5]
    exact (mul_eq_zero_iff_left (pow_ne_zero m (inv_ne_zero hl))).symm

theorem w903469 : w639336 → w744221 := fun o N n d K J _ _ _ G ⟨hG, _, e, γ, hγ⟩ hP => by
  obtain ⟨f1, -, w207706⟩ := o.field N K (AlgebraicClosure K) (v609327 (gen G))
  rw [((o.gen N K J G).2.2.2 _ (algebraMap K (AlgebraicClosure K))).1, (o.field N K (AlgebraicClosure K) (gen G)).2.1] at hP
  have hp : (v609327 (gen G)).IsPrime := by
    rw [← f1]
    exact Ideal.comap_isPrime _ _
  obtain ⟨l, hl⟩ : ∃ l, X l ∉ v609327 (gen G) := not_forall.1 fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2
    ((o.sat N K (gen G)).2.1.le fun l => ⟨1, by rw [pow_one, mul_one]; exact h l⟩))
  obtain ⟨R, _, _, x, x1, ht, hS⟩ := w444335.v779970 (v609327 (gen G)) l hl
  obtain ⟨S, hb⟩ := w638817.v469795 (n := n) o.sat o.gen o.w643805 o.derive x l x1 G hG hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ.2 R _ x hx.1 hx.2
    exact ⟨w, h1, h2⟩
  refine ⟨R, inferInstance, inferInstance, x, ⟨⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, hS⟩, top_unique (ht.ge.trans
    (IntermediateField.adjoin.mono K _ _ (Set.range_subset_iff.2 fun i => ⟨i, l, by rw [x1, div_one]⟩)))⟩,
    hb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n), fun α hα => ?_⟩
  refine w590152.v537254 x l x1 ht (v609327 (gen G)) hS ((v609327 (gen G)).map (map (algebraMap K (AlgebraicClosure K)))) (fun f => ?_)
    (fun u v β h => ?_) α hα
  · rw [← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := w590152.proj K (AlgebraicClosure K)
    obtain ⟨g, h1, h2⟩ := w207706 (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, w590152.const π 1 (g 0) (h1 0), w590152.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end w675311.B
