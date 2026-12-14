module
public import P.M63776
public import P.M35996
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328
open MvPolynomial w439130.V.w618655
open Fintype (card)

variable {σ : Type}

private def w809924 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem w229728 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (w809924 y H).eval x = aeval (fun o : Option σ => o.elim x y) H := by
  have key : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) = (aeval fun o : Option σ => o.elim x y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun key H

private theorem w593318 {K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : w809924 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ))
  intro h
  apply hH
  apply (optionEquivLeft ℤ σ).injective
  rw [map_zero]
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_zero]
  exact h

private theorem w878682 {K : Type} [Field K] (y : σ → K) {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : v992012 g H) : (w809924 y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans (w450958.w670129 hH).1

private def w986759 (g : ℕ) (m : σ → Fin (g + 1)) [Finite σ] : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

private theorem w775949 {g : ℕ} {H : MvPolynomial σ ℤ} (hH : v992012 g H) (d : σ →₀ ℕ) :
    (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.mp hd]
    simp

private theorem w241894 (g : ℕ) [Fintype σ] [DecidableEq σ] :
    {H : MvPolynomial σ ℤ | v992012 g H}.Finite ∧
      {H : MvPolynomial σ ℤ | v992012 g H}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ card σ := by
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (w986759 g m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | v992012 g H}, ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (w986759 g m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast w775949 hH (w986759 g m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | v992012 g H} := by
    intro H hH H' w837062 h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : w986759 g (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [w986759]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, v992012 g P → P.coeff d = 0 := by
        intro P hP
        apply notMem_support_iff.mp
        intro hmem
        have := (w450958.w663916 P hmem i).trans hP.1
        omega
      rw [zero H hH, zero H' w837062]
  have hT : (T : Set ((σ → Fin (g + 1)) → ℤ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_finite_image (hT.subset (Set.image_subset_iff.mpr maps)) inj, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn ψ maps inj hT).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
    Fintype.card_fun, Fintype.card_fin]
  congr 1
  have h2 : (2 : ℤ) ^ g = ((2 ^ g : ℕ) : ℤ) := by push_cast; rfl
  rw [h2]
  omega

private theorem w401237 (E : w198150) (g : ℕ) (hτ : card E.τ ≤ g) :
    {f | w854558 g E.y f}.Finite ∧ {f | w854558 g E.y f}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
  classical
  obtain ⟨hB, hcard⟩ := w241894 (σ := Option E.τ) g
  set R : Finset E.K := hB.toFinset.biUnion fun H => (w809924 E.y H).roots.toFinset
  have sub : {f | w854558 g E.y f} ⊆ R := by
    rintro f ⟨H, w152520, hH, hf⟩
    simp only [R, Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Finset.mem_coe,
      Multiset.mem_toFinset, exists_prop]
    refine ⟨H, hH, (Polynomial.mem_roots (w593318 E.indep w152520)).mpr ?_⟩
    rw [Polynomial.IsRoot.def, w229728]
    exact hf
  refine ⟨R.finite_toSet.subset sub, ?_⟩
  calc {f | w854558 g E.y f}.ncard ≤ R.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub R.finite_toSet
    _ ≤ ∑ H ∈ hB.toFinset, (w809924 E.y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ hB.toFinset.card * g := by
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro H hH
        rw [Set.Finite.mem_toFinset] at hH
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (w878682 E.y hH))
    _ ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
        apply Nat.mul_le_mul_right
        rw [← Set.ncard_eq_toFinset_card _ hB]
        refine hcard.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
        rw [Fintype.card_option]
        omega

private theorem v708517 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g ≤ G^[6] g := by
  have l1 : g ≤ G^[1] g := hG.w016201 1 g
  have w802905 : 1 ≤ G^[1] g := by have := hG.w877084 1 g; omega
  have t2 : 2 ≤ G^[2] g := by have := hG.w877084 2 g; omega
  have p2 : 2 ^ g ≤ G^[2] g := hG.w089393 l1
  have w894543 : 2 * 2 ^ g ≤ G^[3] g := hG.v904578 t2 p2
  have w560602 : 2 * 2 ^ g + 1 ≤ G^[4] g := hG.v707039 w894543 (hG.up w802905 (by norm_num))
  have s2 : g + 1 ≤ G^[2] g := hG.v707039 l1 w802905
  have w862949 : (g + 1) ^ (g + 1) ≤ G^[4] g := hG.up (hG.v049081 s2 s2) (by norm_num)
  exact hG.v904578 (hG.v049081 w560602 w862949) (hG.w016201 5 g)

theorem w919655 : w585111 := fun _ _ hL E g hτ =>
  ⟨(w401237 E g hτ).1, (w401237 E g hτ).2.trans (hL.le (v708517 hL.1 g) (by norm_num))⟩

end w439130.V.w214750.v518328
