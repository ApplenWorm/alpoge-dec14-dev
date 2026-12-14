import P.M71681

noncomputable section

namespace w439130.w611278.w732448

open Function

section w572159

open Polynomial
open scoped Pointwise

theorem w029088 {B F : Type*} [CommRing B] [CommRing F] [IsDomain F]
    (e e' : B →+* F) (O : Finset B) (x : B) (hx : x ∈ O)
    (h : ∀ n, e ((∏ y ∈ O, (X - C y)).coeff n) = e' ((∏ y ∈ O, (X - C y)).coeff n)) :
    ∃ y ∈ O, e' x = e y := by
  have hm : (∏ y ∈ O, (X - C y)).map e = (∏ y ∈ O, (X - C y)).map e' := by
    ext n
    simp only [Polynomial.coeff_map]
    exact h n
  have h0 : ((∏ y ∈ O, (X - C y)).map e').eval (e' x) = 0 := by
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  rw [← hm, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨y, hy, hy0⟩ := h0
  refine ⟨y, hy, ?_⟩
  simpa [sub_eq_zero] using hy0

theorem w473020 {B : Type*} [CommRing B] (g : B →+* B) (hg : Injective g)
    (O : Finset B) (hO : ∀ y ∈ O, g y ∈ O) (n : ℕ) :
    g ((∏ y ∈ O, (X - C y)).coeff n) = (∏ y ∈ O, (X - C y)).coeff n := by
  classical
  have w102701 : O.image g = O :=
    Finset.eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact hO y hy)
      (by rw [Finset.card_image_of_injective O hg])
  rw [← Polynomial.coeff_map, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [← Finset.prod_image (f := fun y => X - C y) hg.injOn, w102701]

def w338937 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (S : Subring Ω)
    (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) : S →+* S :=
  (σ.toRingEquiv.toRingHom.comp S.subtype).codRestrict S (fun x => h σ x x.2)

theorem w899618 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) (x : S) :
    (w338937 S h σ x : Ω) = σ x := rfl

theorem w611625 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ τ : Ω ≃ₐ[L] Ω) :
    (w338937 S h σ).comp (w338937 S h τ) =
      w338937 S h (σ * τ) := by
  ext x
  rfl

theorem w305604 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) :
    w338937 S h 1 = RingHom.id S := by
  ext x
  rfl

theorem w337193 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) :
    Injective (w338937 S h σ) := fun _ _ hab =>
  Subtype.ext (σ.injective (congrArg Subtype.val hab))

theorem w799064 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    [Algebra.IsIntegral L Ω] (x : Ω) (Z : Set Ω) : IsOpen {σ : Ω ≃ₐ[L] Ω | σ x ∈ Z} := by
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨σ • (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x : Set (Ω ≃ₐ[L] Ω)), ?_,
    (stabilizer_isOpen_of_isIntegral x).leftCoset σ, ⟨1, one_mem _, mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have w040810 : τ x = x := hτ
  show (σ * τ) x ∈ Z
  rw [AlgEquiv.mul_apply, w040810]
  exact hσ

theorem w960876 {L Ω F : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω]
    [Field F] (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F)
    (he : ∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) (t : Finset S) :
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ a ∈ t, e' a = e (w338937 S h σ a) := by
  classical
  set ρ := w338937 S h with hρ
  let x : MvPolynomial S S := ∑ a ∈ t, MvPolynomial.X a * MvPolynomial.C a
  let Ψ : (t → S) → MvPolynomial S S := fun w =>
    ∑ b : t, MvPolynomial.X (b : S) * MvPolynomial.C (w b)
  have w529891 : ∀ σ, MvPolynomial.map (ρ σ) x = Ψ (fun b => ρ σ b) := by
    intro σ
    simp only [x, Ψ, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    exact (Finset.sum_coe_sort t (fun a => MvPolynomial.X a * MvPolynomial.C (ρ σ a))).symm
  let w059429 : Set (MvPolynomial S S) := Set.range fun σ => MvPolynomial.map (ρ σ) x
  have hfin : w059429.Finite := by
    let W : Set (t → S) := {w | ∀ a : t, (w a : Ω) ∈ (minpoly L ((a : S) : Ω)).rootSet Ω}
    have hpi : (Set.univ.pi fun a : t => (minpoly L ((a : S) : Ω)).rootSet Ω).Finite :=
      Set.Finite.pi (fun a => Polynomial.rootSet_finite _ _)
    have hinj : Injective fun (w : t → S) (a : t) => (w a : Ω) := fun w w' hw =>
      funext fun a => Subtype.ext (congrFun hw a)
    have hW : W.Finite :=
      (hpi.preimage hinj.injOn).subset (fun w hw a _ => hw a)
    refine (hW.image Ψ).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨fun b => ρ σ b, fun a => ?_, (w529891 σ).symm⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    rw [hρ, w899618, ← AlgEquiv.coe_toAlgHom,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let O := hfin.toFinset
  have w538510 : x ∈ O := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨1, by simp only [hρ, w305604, MvPolynomial.map_id]⟩
  have hO : ∀ σ, ∀ y ∈ O, MvPolynomial.map (ρ σ) y ∈ O := by
    intro σ y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨τ, rfl⟩ := hy
    exact ⟨σ * τ, by simp only [hρ, MvPolynomial.map_map, w611625]⟩
  obtain ⟨y, hy, hxy⟩ := w029088 (MvPolynomial.map e) (MvPolynomial.map e') O x w538510
    (by
      intro n
      ext m
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      set d := ((∏ y ∈ O, (X - C y)).coeff n).coeff m
      have hfix : ∀ σ : Ω ≃ₐ[L] Ω, σ (d : Ω) = d := by
        intro σ
        have := congrArg (fun p : MvPolynomial S S => p.coeff m)
          (w473020 (MvPolynomial.map (ρ σ))
          (MvPolynomial.map_injective _ (w337193 S h σ)) O (hO σ) n)
        simp only [MvPolynomial.coeff_map] at this
        exact congrArg Subtype.val this
      obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (d : Ω)).2 hfix
      exact he d c hc.symm)
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨σ, rfl⟩ := hy
  refine ⟨σ, fun a ha => ?_⟩
  have := congrArg (MvPolynomial.eval fun b => if b = a then (1 : F) else 0) hxy
  simpa [x, map_sum, MvPolynomial.map_X, MvPolynomial.map_C, ha] using this

end w572159

theorem w485339 : v935882 := by
  intro L Ω F _ _ _ _ _ S h e e' he
  classical
  let w779472 : S → Set (Ω ≃ₐ[L] Ω) := fun a => {σ | e' a = e (w338937 S h σ a)}
  have hC : ∀ a, IsClosed (w779472 a) := by
    intro a
    have w214820 : w779472 a = {σ : Ω ≃ₐ[L] Ω | σ (a : Ω) ∈ {y | ∃ hy : y ∈ S, e' a = e ⟨y, hy⟩}} := by
      ext σ
      exact ⟨fun hσ => ⟨_, hσ⟩, fun ⟨_, hσ⟩ => hσ⟩
    rw [w214820, ← isOpen_compl_iff]
    exact w799064 (L := L) (a : Ω) {y | ∃ hy : y ∈ S, e' a = e ⟨y, hy⟩}ᶜ
  by_contra w713276
  have hdis : Disjoint (Set.univ : Set (Ω ≃ₐ[L] Ω)) (⋂ a, w779472 a) := by
    rw [Set.disjoint_left]
    intro σ _ hσ
    exact w713276 ⟨σ, fun x => Set.mem_iInter.1 hσ x⟩
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed w779472 hC hdis
  obtain ⟨σ, hσ⟩ := w960876 S h e e' he u
  exact Set.disjoint_left.1 hu (Set.mem_univ σ) (Set.mem_iInter₂.2 fun a ha => hσ a ha)

end w439130.w611278.w732448
