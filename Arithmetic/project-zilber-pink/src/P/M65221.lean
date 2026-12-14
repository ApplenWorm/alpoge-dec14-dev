import Mathlib
import P.M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.B.v232118

noncomputable section

theorem w913582 {V : Type} (w847787 : Finset V) (j : V) (hj : j ∉ w847787) (G : MvPolynomial V ℂ)
    (hG : G ∈ MvPolynomial.supported ℂ (insert j (↑w847787 : Set V))) (w736210 : G ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial w847787 ℂ), Q ≠ 0 ∧ Q.natDegree ≤ MvPolynomial.degreeOf j G ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j))
          (Q.map (φ.comp (MvPolynomial.rename (Subtype.val : w847787 → V)).toRingHom)) = φ G := by
  classical
  let W := {v : V // v ≠ j}
  let e : Option W ≃ V := Equiv.optionSubtypeNe j
  let E : MvPolynomial V ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ W)
  have w074646 : E (MvPolynomial.X j) = Polynomial.X := by
    have h1 : e.symm j = none := e.symm_apply_eq.2 rfl
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h1,
      MvPolynomial.optionEquivLeft_X_none]
  let incl : w847787 → W := fun i => ⟨i.1, fun h => hj (h ▸ i.2)⟩
  have w579090 : Function.Injective incl := by
    intro a b h
    exact Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  have w952469 : ∀ i : w847787, E (MvPolynomial.X i.1) = Polynomial.C (MvPolynomial.X (incl i)) := by
    intro i
    have w713276 : i.1 ≠ j := fun h => hj (h ▸ i.2)
    simp [E, e, Equiv.optionSubtypeNe_symm_of_ne w713276, MvPolynomial.optionEquivLeft_X_some, incl]
  let ρ : MvPolynomial w847787 ℂ →ₐ[ℂ] MvPolynomial W ℂ := MvPolynomial.rename incl
  let Φ : Polynomial (MvPolynomial w847787 ℂ) →ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    Polynomial.mapAlgHom ρ
  have hmem : E G ∈ Φ.range := by
    have hle : MvPolynomial.supported ℂ (insert j (↑w847787 : Set V)) ≤
        Φ.range.comap E.toAlgHom := by
      rw [MvPolynomial.supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, w573381, rfl⟩
      rcases w573381 with rfl | w573381
      · exact ⟨Polynomial.X, by simp [Φ, w074646]⟩
      · refine ⟨Polynomial.C (MvPolynomial.X ⟨v, w573381⟩), ?_⟩
        have := w952469 ⟨v, w573381⟩
        simp [Φ, ρ, this]
    exact hle hG
  obtain ⟨Q, hQ⟩ := hmem
  have w458528 : Q.map ρ.toRingHom = E G := by
    rw [← hQ]; simp [Φ]
  have w736581 : Function.Injective ρ.toRingHom := MvPolynomial.rename_injective incl w579090
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro rfl
    apply w736210
    have : E G = 0 := by rw [← w458528]; simp
    simpa using this
  · rw [← Polynomial.natDegree_map_eq_of_injective w736581, w458528]
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft]
    have h1 : (none : Option W) = e.symm j := (Equiv.optionSubtypeNe_symm_self j).symm
    rw [MvPolynomial.renameEquiv_apply, h1, MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
  · intro B _ φ
    let ψ : Polynomial (MvPolynomial W ℂ) →+* B := φ.comp E.symm.toRingEquiv.toRingHom
    have hψ : ψ = Polynomial.eval₂RingHom (ψ.comp Polynomial.C) (φ (MvPolynomial.X j)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        simp [ψ, ← w074646]
    have hcomp : (ψ.comp Polynomial.C).comp ρ.toRingHom =
        φ.comp (MvPolynomial.rename (Subtype.val : w847787 → V)).toRingHom := by
      have : (E.symm.toAlgHom.comp ((Polynomial.CAlgHom (R := ℂ)).comp ρ)) =
          MvPolynomial.rename (Subtype.val : w847787 → V) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        change E.symm _ = _
        rw [AlgEquiv.symm_apply_eq, w952469 i]
        simp [ρ]
      have hC : ∀ p : ℂ, E.symm (Polynomial.C (MvPolynomial.C p)) = MvPolynomial.C p := by
        intro p
        rw [AlgEquiv.symm_apply_eq]
        simp [E, MvPolynomial.optionEquivLeft_C]
      ext p
      · simp only [RingHom.comp_apply]
        simp [ψ, ρ, hC]
      · simp only [RingHom.comp_apply]
        rw [← this]; simp [ψ]
    have key : φ G = ψ (Q.map ρ.toRingHom) := by
      rw [w458528]; simp [ψ]
    rw [key, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp, Polynomial.eval_map]

abbrev w871030 {V : Type} (w847787 : Finset V) : Type := FractionRing (MvPolynomial w847787 ℂ)

abbrev w925012 {V : Type} (w847787 : Finset V) : Type := AlgebraicClosure (w871030 w847787)

theorem w523502 {V : Type} (w847787 : Finset V) :
    Function.Injective (algebraMap (MvPolynomial w847787 ℂ) (w925012 w847787)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial w847787 ℂ) (w871030 w847787) (w925012 w847787)]
  exact (algebraMap (w871030 w847787) (w925012 w847787)).injective.comp (IsFractionRing.injective _ _)


theorem w309672 (R S M : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Field M] [IsAlgClosed M] [Algebra R M]
    (hS : Function.Injective (algebraMap R S)) (hM : Function.Injective (algebraMap R M))
    (halg : Algebra.IsAlgebraic R S) :
    ∃ ψ : S →ₐ[R] M, Function.Injective ψ := by
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hS
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 hM
  let w676521 : S →ₐ[R] M := IsAlgClosed.lift
  refine ⟨w676521, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra w713276
  have hc := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker w676521) w713276
    (RingHom.mem_ker.2 hx) (halg.isAlgebraic x)
  apply hc
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_comap, RingHom.mem_ker] at hy
  have e1 : algebraMap R M y = 0 := by
    rw [← w676521.commutes]; exact hy
  rw [Ideal.mem_bot]
  exact hM (by rw [e1, map_zero])

theorem w128482 {V : Type} (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] (g : MvPolynomial V ℂ →+* S) (hg : Function.Surjective g)
    (hC : ∀ c : ℂ, ∃ r : R, algebraMap R S r = g (MvPolynomial.C c))
    (hX : ∀ v, IsAlgebraic R (g (MvPolynomial.X v))) : Algebra.IsAlgebraic R S := by
  constructor
  intro a
  obtain ⟨f, rfl⟩ := hg a
  have hf : g f ∈ Subalgebra.algebraicClosure R S := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨r, hr⟩ := hC c
      rw [← hr]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact mul_mem hp ((Subalgebra.mem_algebraicClosure _ _).2 (hX v))
  exact (Subalgebra.mem_algebraicClosure _ _).1 hf

theorem v134199 {V : Type} (w847787 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ)
    (hG : ∀ j, j ∉ w847787 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑w847787 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ)
    (𝔭 : Ideal (MvPolynomial V ℂ)) (w233979 : 𝔭 ∈ w109742 w847787 G) :
    ∃ ψ : MvPolynomial V ℂ →+* w925012 w847787, RingHom.ker ψ = 𝔭 ∧
      ψ.comp (MvPolynomial.rename (Subtype.val : w847787 → V)).toRingHom =
        algebraMap (MvPolynomial w847787 ℂ) (w925012 w847787) := by
  classical
  obtain ⟨hprime, w961278, w562577⟩ := w233979
  haveI := hprime
  letI : Algebra (MvPolynomial w847787 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) :=
    ((Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : w847787 → V)).toRingHom).toAlgebra
  have w428092 : ∀ p, algebraMap (MvPolynomial w847787 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.rename (Subtype.val : w847787 → V) p) := fun p => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial w847787 ℂ) (MvPolynomial V ℂ ⧸ 𝔭)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [w428092, Ideal.Quotient.eq_zero_iff_mem] at hp
    have hs : MvPolynomial.rename (Subtype.val : w847787 → V) p ∈
        MvPolynomial.supported ℂ (↑w847787 : Set V) := by
      rw [MvPolynomial.supported_eq_range_rename]; exact ⟨p, rfl⟩
    have h0 := w562577 _ hs hp
    exact MvPolynomial.rename_injective _ Subtype.val_injective (by rw [map_zero]; exact h0)
  have hX : ∀ v, IsAlgebraic (MvPolynomial w847787 ℂ)
      (Ideal.Quotient.mk 𝔭 (MvPolynomial.X v : MvPolynomial V ℂ)) := by
    intro v
    by_cases w573381 : v ∈ w847787
    · have e1 : Ideal.Quotient.mk 𝔭 (MvPolynomial.X v) =
          algebraMap (MvPolynomial w847787 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (MvPolynomial.X ⟨v, w573381⟩) := by
        rw [w428092]
        exact (congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_X Subtype.val ⟨v, w573381⟩)).symm
      rw [e1]; exact isAlgebraic_algebraMap _
    · obtain ⟨h0, hs, -⟩ := hG v w573381
      obtain ⟨Q, w307765, -, w000881⟩ := w913582 w847787 v w573381 (G v) hs h0
      refine ⟨Q, w307765, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have e2 := w000881 (MvPolynomial V ℂ ⧸ 𝔭) (Ideal.Quotient.mk 𝔭)
      have w694113 : algebraMap (MvPolynomial w847787 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) =
          (Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : w847787 → V)).toRingHom := rfl
      rw [w694113, e2, Ideal.Quotient.eq_zero_iff_mem]
      exact w961278 v w573381
  have halg : Algebra.IsAlgebraic (MvPolynomial w847787 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) := by
    refine w128482 _ _ (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective ?_ hX
    intro c
    refine ⟨MvPolynomial.C c, ?_⟩
    rw [w428092]
    exact congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_C Subtype.val c)
  obtain ⟨w676521, w504324⟩ := w309672 (MvPolynomial w847787 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (w925012 w847787)
    inj (w523502 w847787) halg
  refine ⟨w676521.toRingHom.comp (Ideal.Quotient.mk 𝔭), ?_, ?_⟩
  · ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff w676521 w504324, Ideal.Quotient.eq_zero_iff_mem]
  · refine RingHom.ext fun p => ?_
    show w676521 (algebraMap (MvPolynomial w847787 ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p) = _
    exact w676521.commutes p

theorem w419360 : w211692.B.w468327 := by
  intro V _ w847787 δ G hG
  classical
  let P0 := MvPolynomial w847787 ℂ
  let L := w925012 w847787
  let ι := algebraMap P0 L
  let θ : P0 →+* MvPolynomial V ℂ := (MvPolynomial.rename (Subtype.val : w847787 → V)).toRingHom
  let N := {j : V // j ∉ w847787}
  have hQ : ∀ j : N, ∃ Q : Polynomial P0, Q ≠ 0 ∧ Q.natDegree ≤ δ ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j.1)) (Q.map (φ.comp θ)) = φ (G j.1) := by
    intro j
    obtain ⟨h0, hs, hd⟩ := hG j.1 j.2
    obtain ⟨Q, w307765, w308868, w000881⟩ := w913582 w847787 j.1 j.2 (G j.1) hs h0
    exact ⟨Q, w307765, w308868.trans hd, w000881⟩
  choose Q w307765 w308868 w075955 using hQ
  have hψ : ∀ 𝔭 (_ : 𝔭 ∈ w109742 w847787 G), ∃ ψ : MvPolynomial V ℂ →+* L, RingHom.ker ψ = 𝔭 ∧
      ψ.comp θ = ι := fun 𝔭 h => v134199 w847787 δ G hG 𝔭 h
  have key : ∀ 𝔭 (h : 𝔭 ∈ w109742 w847787 G) p, Classical.choose (hψ 𝔭 h) (θ p) = ι p := by
    intro 𝔭 h p
    rw [← RingHom.comp_apply, (Classical.choose_spec (hψ 𝔭 h)).2]
  let R : N → Finset L := fun j => ((Q j).map ι).roots.toFinset
  let T : Finset (N → L) := Fintype.piFinset R
  let F : Ideal (MvPolynomial V ℂ) → (N → L) := fun 𝔭 =>
    if h : 𝔭 ∈ w109742 w847787 G then fun j => (Classical.choose (hψ 𝔭 h)) (MvPolynomial.X j.1)
    else 0
  have hF : ∀ 𝔭 ∈ w109742 w847787 G, F 𝔭 ∈ (↑T : Set (N → L)) := by
    intro 𝔭 h
    have w441061 := (Classical.choose_spec (hψ 𝔭 h)).1
    have hcomp := (Classical.choose_spec (hψ 𝔭 h)).2
    simp only [F, dif_pos h]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have w713276 : (Q j).map ι ≠ 0 := (Polynomial.map_ne_zero_iff (w523502 w847787)).2 (w307765 j)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots w713276, Polynomial.IsRoot.def]
    have e1 := w075955 j L (Classical.choose (hψ 𝔭 h))
    rw [hcomp] at e1
    rw [e1, ← RingHom.mem_ker, w441061]
    exact h.2.1 j.1 j.2
  have hinj : Set.InjOn F (w109742 w847787 G) := by
    intro 𝔭 h 𝔮 h' heq
    simp only [F, dif_pos h, dif_pos h'] at heq
    have w214820 : Classical.choose (hψ 𝔭 h) = Classical.choose (hψ 𝔮 h') := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e1 : (MvPolynomial.C r : MvPolynomial V ℂ) = θ (MvPolynomial.C r) :=
          (MvPolynomial.rename_C Subtype.val r).symm
        rw [e1, key 𝔭 h, key 𝔮 h']
      · intro v
        by_cases w573381 : v ∈ w847787
        · have e1 : (MvPolynomial.X v : MvPolynomial V ℂ) = θ (MvPolynomial.X ⟨v, w573381⟩) :=
            (MvPolynomial.rename_X Subtype.val ⟨v, w573381⟩).symm
          rw [e1, key 𝔭 h, key 𝔮 h']
        · exact congrFun heq ⟨v, w573381⟩
    rw [← (Classical.choose_spec (hψ 𝔭 h)).1, ← (Classical.choose_spec (hψ 𝔮 h')).1, w214820]
  have hfin : (w109742 w847787 G).Finite :=
    Set.Finite.of_finite_image
      ((T.finite_toSet).subset (by rintro _ ⟨𝔭, h, rfl⟩; exact hF 𝔭 h)) hinj
  have hR : ∀ j ∈ (Finset.univ : Finset N), (R j).card ≤ δ := fun j _ =>
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (w308868 j)))
  refine ⟨hfin, ?_⟩
  calc (w109742 w847787 G).ncard ≤ (↑T : Set (N → L)).ncard :=
        Set.ncard_le_ncard_of_injOn F hF hinj T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = ∏ j, (R j).card := Fintype.card_piFinset R
    _ ≤ δ ^ (Finset.univ : Finset N).card := Finset.prod_le_pow_card _ _ _ hR
    _ = δ ^ (Fintype.card V - w847787.card) := by
        congr 1
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]

end

end w211692.B.v232118
