module
public import P.M39924
public import P.M49128
public import P.M82635
public import P.M80761
public import P.M55931
public import P.M27299

@[expose] public section

namespace w387988.v622112


open Polynomial UpperHalfPlane Filter

private lemma w038668 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => w949631 (ofComplex z)) (τ : ℂ) :=
  (DifferentiableOn.analyticOnNhd (fun z hz =>
    (w103145 ⟨z, hz⟩).differentiableAt.differentiableWithinAt)
    isOpen_upperHalfPlaneSet) τ τ.im_pos

private lemma w164254 {K : Subfield ℂ} (x₀ : K) (y : ℂ) :
    (evalRingHom y).comp ((mapRingHom K.subtype).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id K)) ![Polynomial.C x₀, Polynomial.X])) =
    (MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    fin_cases i <;> simp

private lemma w938240 {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (x₀ : K) (y : ℂ) :
    ((w376912 (RingHom.id K) Q x₀).map (mapRingHom K.subtype)).map (evalRingHom y) =
      Q.map ((MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype)) := by
  rw [w376912, Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc,
    ← w164254 x₀ y]

theorem w673997 {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (hQ : Q.Monic) {ιF : Type} [Fintype ιF] (F : ιF → ℍ → ℍ → ℂ)
    (w728137 : ∀ z₁ z₂ : ℍ, Q.map ((MvPolynomial.eval ![w949631 z₁, w949631 z₂]).comp
      (MvPolynomial.map K.subtype)) = ∏ k, (X - C (F k z₁ z₂)))
    (τ₀ τ₁ : ℍ) (x₀ x₁ : K) (hx₀ : (x₀ : ℂ) = w949631 τ₀) (hx₁ : (x₁ : ℂ) = w949631 τ₁)
    (h0 : w949631 τ₁ ≠ 0) (h1728 : w949631 τ₁ ≠ 1728) (e : ℕ)
    (hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (w376912 (RingHom.id K) Q x₀).coeff i) ∧
    ∀ (k₀ : ιF) (H : ℂ → ℂ), ContinuousAt H τ₁ →
      (∀ᶠ z in nhds (τ₁ : ℂ), F k₀ τ₀ (ofComplex z) = (w949631 (ofComplex z) - w949631 τ₁) ^ e * H z) →
      ∀ h : H τ₁ ∈ K, (w147784 (w376912 (RingHom.id K) Q x₀) x₁ e).IsRoot ⟨H τ₁, h⟩ := by
  classical
  set S := w376912 (RingHom.id K) Q x₀ with hS
  have w595159 : S.Monic := hQ.map _
  have w911580 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have hcard : Fintype.card ιF = Q.natDegree := by
    have h := congrArg natDegree (w728137 τ₀ τ₀)
    rw [hQ.natDegree_map, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)] at h
    simpa using h.symm
  have hP : ∀ w : ℍ, (S.map (mapRingHom K.subtype)).map (evalRingHom (w949631 w)) =
      ∏ k, (X - C (F k τ₀ w)) := by
    intro w
    rw [hS, w938240, hx₀]
    exact w728137 τ₀ w
  have w639332 : ∀ i ≤ Q.natDegree, ∀ z : ℂ,
      ((S.coeff i).map K.subtype).eval (w949631 (ofComplex z)) =
        ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) := by
    intro i hi z
    have h3 := congrArg (fun p => p.coeff i) (hP (ofComplex z))
    simp only [coeff_map, coe_mapRingHom, coe_evalRingHom] at h3
    rw [h3]
    simp_rw [sub_eq_add_neg, ← map_neg C]
    rw [Finset.prod_X_add_C_coeff _ _ (by simpa [hcard] using hi)]
    simp only [Finset.card_univ, hcard]
  have hdvd : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ S.coeff i := by
    intro i
    by_cases hi : i ≤ Q.natDegree
    swap
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
    apply w302526 K.subtype _ τ₁ x₁ hx₁ h0 h1728
    rw [show (fun z : ℂ => ((S.coeff i).map K.subtype).eval (w949631 (ofComplex z))) =
      fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) from funext (w639332 i hi)]
    have hg : ∀ k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
        ∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (z - τ₁) ^ e • g z :=
      fun k => (natCast_le_analyticOrderAt (hF k).1).mp (hF k).2
    choose g hga w566702 using hg
    refine (natCast_le_analyticOrderAt ?_).mpr
      ⟨fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
        ∏ k ∈ t, -g k z, ?_, ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hF k).1.neg
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hga k).neg
    · filter_upwards [Filter.eventually_all.mpr w566702] with z hz
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.prod_congr rfl fun k _ => show -F k τ₀ (ofComplex z) =
        (z - τ₁) ^ e * -g k z by rw [hz k, smul_eq_mul]; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2, ← pow_mul, mul_comm e]
  refine ⟨hdvd, ?_⟩
  intro k₀ H w069535 w918774 hmem
  have hq : ∀ k, ∃ w940399 : ℂ → ℂ, AnalyticAt ℂ w940399 τ₁ ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (w949631 (ofComplex z) - w949631 τ₁) ^ e * w940399 z) ∧
      (analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ = e → w940399 τ₁ ≠ 0) :=
    fun k => w327602 (hF k).1 h0 h1728 e (hF k).2
  choose w940399 w385214 w067957 _ using hq
  let H' : ιF → ℂ → ℂ := fun k => if k = k₀ then H else w940399 k
  have w112085 := w038668 τ₁
  have w173942 : ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, w949631 (ofComplex z) ≠ (x₁ : ℂ) := by
    rcases w112085.eventually_eq_or_eventually_ne (analyticAt_const (v := (x₁ : ℂ))) with h | h
    · exfalso
      have htop : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt
          (fun z : ℂ => ((X - C x₁).map K.subtype).eval (w949631 (ofComplex z))) (τ₁ : ℂ) := by
        rw [analyticOrderAt_eq_top.mpr]
        · exact le_top
        · filter_upwards [h] with z hz
          simp [hz]
      have hd := w302526 K.subtype (X - C x₁) τ₁ x₁ hx₁ h0 h1728 2 htop
      have := natDegree_le_of_dvd hd (X_sub_C_ne_zero x₁)
      simp at this
    · exact h
  have w432456 := w038684 (Q := S.map (mapRingHom K.subtype))
    (w595159.map _) (x := (x₁ : ℂ)) (z₀ := (τ₁ : ℂ)) (e := e)
    (J := fun z => w949631 (ofComplex z)) w112085.continuousAt
    (by simp only [ofComplex_apply, hx₁]) w173942
    (F := fun k z => F k τ₀ (ofComplex z)) (H := H')
    (fun k => by
      by_cases hk : k = k₀
      · simp only [H', hk, ite_true]; exact w069535
      · simp only [H', hk, ite_false]; exact (w385214 k).continuousAt)
    (by
      refine Filter.eventually_all.mpr fun k => ?_
      by_cases hk : k = k₀
      · subst hk
        filter_upwards [w918774] with z hz
        simp only [H', ite_true, hz, hx₁]
      · filter_upwards [w067957 k] with z hz
        simp only [H', hk, ite_false, hz, hx₁])
    (Filter.Eventually.of_forall fun z => hP (ofComplex z))
    (by
      intro i
      rw [(w595159).natDegree_map, w911580, coeff_map, coe_mapRingHom]
      simpa using Polynomial.map_dvd K.subtype (hdvd i))
    k₀
  simp only [H', ite_true] at w432456
  rw [← isRoot_map_iff (f := K.subtype) Subtype.coe_injective, w761143]
  exact w432456

end w387988.v622112
