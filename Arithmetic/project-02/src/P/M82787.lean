module
public import P.M77372

@[expose] public section

noncomputable section
namespace w387988.w430892.w306279
open MvPolynomial

private theorem w098110 {ι B : Type} [Field B]
    (f g : MvPolynomial ι ℚ →+* B) (h : ∀ i, f (X i) = g (X i)) (p : MvPolynomial ι ℚ) : f p = g p := by
  have hfg : f = g := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) h
    have h1 := eq_ratCast (f.comp MvPolynomial.C) c
    have h2 := eq_ratCast (g.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  rw [hfg]

theorem w137020 {E C σ τ : Type} [Field E] [Field C] [CharZero C] [Algebra E C] (y : σ → C) (e : τ → σ)
    {M : ℕ} (w848416 : Fin M → E) (F' : Subfield E) (hγ : ∀ j, w848416 j ∈ F') {t : C}
    (ht : t ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim (fun i => y (e i)) fun j => algebraMap E C (w848416 j)))) :
    ∃ P Q : MvPolynomial σ E, (∀ m, P.coeff m ∈ F') ∧ (∀ m, Q.coeff m ∈ F') ∧ aeval y Q ≠ 0 ∧
      t * aeval y Q = aeval y P := by
  classical
  haveI : CharZero E := RingHom.charZero (algebraMap E C)
  haveI : CharZero F' := RingHom.charZero F'.subtype
  set z : τ ⊕ Fin M → C := Sum.elim (fun i => y (e i)) fun j => algebraMap E C (w848416 j)
  rw [IntermediateField.mem_adjoin_iff_div] at ht
  obtain ⟨a, ha, b, hb, hab⟩ := ht
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨P₀, rfl⟩ := (AlgHom.mem_range _).1 ha
  obtain ⟨Q₀, rfl⟩ := (AlgHom.mem_range _).1 hb
  let sub : MvPolynomial (τ ⊕ Fin M) ℚ →ₐ[ℚ] MvPolynomial σ F' :=
    aeval (Sum.elim (fun i => X (e i)) fun j => MvPolynomial.C ⟨w848416 j, hγ j⟩)
  let lift : MvPolynomial (τ ⊕ Fin M) ℚ →+* MvPolynomial σ E := (map F'.subtype).comp sub.toRingHom
  have hcoeff : ∀ g m, (lift g).coeff m ∈ F' := fun g m => by
    simp only [lift, RingHom.comp_apply, coeff_map]
    exact ((sub g).coeff m).2
  have heval : ∀ g, aeval y (lift g) = aeval z g := fun g =>
    w098110 ((aeval y).toRingHom.comp lift) (aeval z).toRingHom
      (fun i => by cases i <;> simp [lift, sub, z]) g
  by_cases hQ : aeval z Q₀ = 0
  · refine ⟨0, 1, by simp, fun m => ?_, by simp, ?_⟩
    · rw [coeff_one]; split_ifs
      · exact one_mem F'
      · exact zero_mem F'
    · rw [hab, hQ]; simp
  · refine ⟨lift P₀, lift Q₀, hcoeff P₀, hcoeff Q₀, by rwa [heval], ?_⟩
    rw [heval, heval, hab]
    exact div_mul_cancel₀ _ hQ

end w387988.w430892.w306279
