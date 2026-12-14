import P.M36312

noncomputable section
namespace w439130.w906888
open NumberField MvPolynomial

section Linear
variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]

private theorem w660548 (f g : MvPolynomial σ R) (j : σ) :
    (f * g).coeff (Finsupp.single j 1) =
      f.coeff 0 * g.coeff (Finsupp.single j 1) + f.coeff (Finsupp.single j 1) * g.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

private theorem w610816 {μ : σ →₀ ℕ} (h : μ.degree = 1) :
    ∃ j, μ = Finsupp.single j 1 := by
  by_cases h0 : μ = 0
  · subst h0
    simp at h
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  refine ⟨j, ?_⟩
  have hle : Finsupp.single j 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  have e : μ = Finsupp.single j 1 + (μ - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  have hd := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at hd
  have h2 : (μ - Finsupp.single j 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  rw [e, h2, add_zero]

end Linear

section Gradient
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private theorem w355892 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (w576920 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private def w466165 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F :=
  fun j => (w576920 s P).coeff (Finsupp.single j 1)

private theorem w367504 (s : Fin r → 𝓞 F) : w466165 s 0 = 0 := by
  funext j
  simp [w466165, w576920]

private theorem w111202 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    w466165 s (P + Q) = w466165 s P + w466165 s Q := by
  funext j
  simp [w466165, w576920]

private theorem w477036 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    w466165 s (P - Q) = w466165 s P - w466165 s Q := by
  funext j
  simp [w466165, w576920]

private theorem w838503 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    w466165 s (P * Q) = aeval s P • w466165 s Q + aeval s Q • w466165 s P := by
  funext j
  have hP := w355892 s P
  have hQ := w355892 s Q
  simp only [w576920] at hP hQ
  simp only [w466165, w576920, map_mul, w660548, hP, hQ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem w693251 (s : Fin r → 𝓞 F) (i : Fin r) : w466165 s (X i) = Pi.single i 1 := by
  funext j
  simp [w466165, w576920, coeff_X', coeff_C, Pi.single_apply, Finsupp.single_left_inj, eq_comm]

private def w481462 (s : Fin r → 𝓞 F) : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) (w466165 s '' (v064536 s : Set (MvPolynomial (Fin r) ℤ)))

private theorem w355107 (s : Fin r → 𝓞 F) {P Q : MvPolynomial (Fin r) ℤ} (h : aeval s P = aeval s Q) :
    (Submodule.Quotient.mk (w466165 s P) : (Fin r → 𝓞 F) ⧸ w481462 s) = Submodule.Quotient.mk (w466165 s Q) := by
  rw [Submodule.Quotient.eq, ← w477036]
  refine Submodule.subset_span ⟨P - Q, ?_, rfl⟩
  change P - Q ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp [h]

private def w382039 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) :
    Derivation ℤ (𝓞 F) ((Fin r → 𝓞 F) ⧸ w481462 s) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => Submodule.Quotient.mk (w466165 s (Function.surjInv hs a))
      map_zero' := by
        rw [w355107 s ((Function.surjInv_eq hs 0).trans (map_zero (aeval s)).symm), w367504]
        rfl
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, ← w111202]
        refine w355107 s ?_
        rw [map_add]
        exact (Function.surjInv_eq hs _).trans
          (congrArg₂ (· + ·) (Function.surjInv_eq hs a) (Function.surjInv_eq hs b)).symm })
    fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      have ha : aeval s (Function.surjInv hs a) = a := Function.surjInv_eq hs a
      have hb : aeval s (Function.surjInv hs b) = b := Function.surjInv_eq hs b
      rw [w355107 s (Q := Function.surjInv hs a * Function.surjInv hs b)
        (by rw [map_mul, ha, hb]; exact Function.surjInv_eq hs _), w838503, ha, hb]

private theorem w531827 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (i : Fin r) :
    w382039 s hs (s i) = Submodule.Quotient.mk (Pi.single i 1) := by
  rw [← w693251]
  exact w355107 s ((Function.surjInv_eq hs (s i)).trans (aeval_X s i).symm)

private theorem w850817 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) {v : Fin r → 𝓞 F}
    (w573381 : v ∈ w481462 s) : ∃ P ∈ v064536 s, w466165 s P = v := by
  induction w573381 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, hP, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, w367504 s⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, Ideal.add_mem _ hP hQ, w111202 s P Q⟩
  | smul c x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ'⟩ := hs c
    have hQ : aeval s Q = c := hQ'
    refine ⟨Q * P, Ideal.mul_mem_left _ _ hP, ?_⟩
    have hP0 : aeval s P = 0 := RingHom.mem_ker.1 hP
    rw [w838503, hQ, hP0, zero_smul, add_zero]

private theorem w036259 (s : Fin r → 𝓞 F) {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ v064536 s)
    (δ : 𝓞 F) (i : Fin r) (h : w466165 s P = δ • Pi.single i 1) :
    w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
  intro μ hμ
  rcases Nat.lt_or_ge μ.degree 1 with h0 | h1
  · obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
    rw [w355892, RingHom.mem_ker.1 hP]
    simp
  · obtain ⟨j, rfl⟩ := w610816 (show μ.degree = 1 by omega)
    have hj := congrFun h j
    simp only [w466165, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, coeff_C_mul, coeff_X']
    simp [Pi.single_apply, Finsupp.single_left_inj, eq_comm]

end Gradient

theorem w202471 : w673687 := by
  intro hK w513829 F _ _ m δ x hδ r s hs
  have w560890 : ∀ i, ∃ P, w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
    intro i
    have w225853 : Submodule.Quotient.mk (δ • Pi.single i 1) = (0 : (Fin r → 𝓞 F) ⧸ w481462 s) := by
      rw [Submodule.Quotient.mk_smul, ← w531827 s hs i,
        ← Derivation.liftKaehlerDifferential_comp_D, ← LinearMap.map_smul, hK F δ (s i) hδ, map_zero]
    obtain ⟨P, hP, hg⟩ := w850817 s hs ((Submodule.Quotient.mk_eq_zero _).1 w225853)
    exact ⟨P, w036259 s hP δ i hg⟩
  obtain ⟨P, hP⟩ := w513829 F r m s δ hs w560890 (C x)
  refine ⟨P, fun μ hμ => ?_⟩
  have h := hP μ hμ
  rw [← map_mul] at h
  exact h

end w439130.w906888
