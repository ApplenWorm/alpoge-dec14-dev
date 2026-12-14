import Mathlib
import P.M14070

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C.w822013

open Polynomial

noncomputable section

variable {r : ℕ}

theorem w953023 (t : Fin r → ℂ) (S : Finset (w297251 t)) :
    ∃ hq : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t hq ≠ 0 ∧
      ∀ c ∈ S, ∃ p : MvPolynomial (Fin r) ℚ,
        (c : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
  have key : ∀ c : w297251 t, ∃ w837989 : MvPolynomial (Fin r) ℚ × MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t w837989.2 ≠ 0 ∧
        (c : ℂ) * MvPolynomial.aeval t w837989.2 = MvPolynomial.aeval t w837989.1 := by
    intro c
    have hc := c.2
    change (c : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range t) at hc
    rw [IntermediateField.mem_adjoin_iff_div] at hc
    obtain ⟨u, hu, v, w573381, huv⟩ := hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hu w573381
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hu
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 w573381
    by_cases w190203 : MvPolynomial.aeval t q = 0
    · exact ⟨(0, 1), by simp, by simp [huv, w190203]⟩
    · exact ⟨(p, q), w190203, by rw [huv]; exact div_mul_cancel₀ _ w190203⟩
  choose w837989 hpq using key
  refine ⟨∏ c ∈ S, (w837989 c).2, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c _ => (hpq c).1
  · intro c hc
    obtain ⟨e, he⟩ : (w837989 c).2 ∣ ∏ c ∈ S, (w837989 c).2 := Finset.dvd_prod_of_mem _ hc
    refine ⟨(w837989 c).1 * e, ?_⟩
    rw [he, map_mul, map_mul, ← mul_assoc, (hpq c).2]

theorem v950857 (t : Fin r → ℂ) (hq : MvPolynomial (Fin r) ℚ)
    (h0 : MvPolynomial.aeval t hq ≠ 0) : ∃ a : Fin r → ℚ, MvPolynomial.eval a hq ≠ 0 := by
  by_contra w713276
  push Not at w713276
  have h1 : hq = 0 := MvPolynomial.funext fun a => by simp [w713276 a]
  exact h0 (by simp [h1])

theorem w838459 (a : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval (fun i => ((a i : ℚ) : w340002)) p = algebraMap ℚ w340002 (MvPolynomial.eval a p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1

instance w214585 : Algebra.IsAlgebraic ℚ w340002 := algebraicClosure.isAlgebraic ℚ ℂ

theorem w495067 (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent w340002 t :=
  ht.extendScalars w340002

theorem v537254 (t : Fin r → ℂ) (w802162 : AlgebraicIndependent w340002 t) (hq : MvPolynomial (Fin r) ℚ)
    (a : Fin r → ℚ) (w846707 : MvPolynomial.aeval t hq ≠ 0) (ha0 : MvPolynomial.eval a hq ≠ 0)
    {n : ℕ} (z : Fin n → ℂ) (f : Fin n → (w297251 t)[X]) (w295639 : ∀ j, (f j).Monic)
    (w432456 : ∀ j, aeval (z j) (f j) = 0)
    (w639332 : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p) :
    ∃ z' : Fin n → w340002, (∀ j, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (f j).natDegree ∧
        aeval (z' j : ℂ) g = 0) ∧
      ∀ P : MvPolynomial (Fin r ⊕ Fin n) w340002, MvPolynomial.aeval (Sum.elim t z) P = 0 →
        MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) (fun j => (z' j : ℂ))) P = 0 := by
  classical
  set h : MvPolynomial (Fin r) w340002 := MvPolynomial.map (algebraMap ℚ w340002) hq with h_def
  let M : Submonoid (MvPolynomial (Fin r) w340002) := Submonoid.powers h
  let L := Localization M
  let w674759 : MvPolynomial (Fin r) w340002 →+* ℂ :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) w340002 →ₐ[w340002] ℂ).toRingHom
  let w129223 : MvPolynomial (Fin r) w340002 →+* w340002 :=
    (MvPolynomial.aeval (fun i => ((a i : ℚ) : w340002)) : MvPolynomial (Fin r) w340002 →ₐ[w340002] w340002).toRingHom
  have w271731 : w674759 h = MvPolynomial.aeval t hq := MvPolynomial.aeval_map_algebraMap w340002 t hq
  have w544393 : ∀ p : MvPolynomial (Fin r) ℚ,
      w674759 (MvPolynomial.map (algebraMap ℚ w340002) p) = MvPolynomial.aeval t p :=
    fun p => MvPolynomial.aeval_map_algebraMap w340002 t p
  have w017389 : ∀ p : MvPolynomial (Fin r) ℚ,
      w129223 (MvPolynomial.map (algebraMap ℚ w340002) p) = algebraMap ℚ w340002 (MvPolynomial.eval a p) := by
    intro p
    change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap ℚ w340002) p) = _
    rw [MvPolynomial.aeval_map_algebraMap, w838459]
  have w632795 : w129223 h ≠ 0 := by
    rw [h_def, w017389]
    exact (_root_.map_ne_zero _).2 ha0
  have w035779 : Function.Injective w674759 := w802162
  have w070823 : ∀ y : M, IsUnit (w674759 y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 (w271731 ▸ w846707)).pow k
  have w598513 : ∀ y : M, IsUnit (w129223 y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 w632795).pow k
  let ι : L →+* ℂ := IsLocalization.lift w070823
  let φ : L →+* w340002 := IsLocalization.lift w598513
  have hι : ∀ p, ι (algebraMap (MvPolynomial (Fin r) w340002) L p) = w674759 p := IsLocalization.lift_eq w070823
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (Fin r) w340002) L p) = w129223 p := IsLocalization.lift_eq w598513
  have w454428 : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff w070823).2 fun p q => ⟨fun e => ?_, fun e => ?_⟩
    · have e2 := congrArg ι e
      rwa [hι, hι] at e2
    · rw [w035779 e]
  letI : Algebra L ℂ := ι.toAlgebra
  have hlift : ∀ j, ∃ q : L[X], q.Monic ∧ q.natDegree = (f j).natDegree ∧
      q.map ι = (f j).map (algebraMap (w297251 t) ℂ) ∧
      ∀ k, ∃ p : MvPolynomial (Fin r) ℚ,
        q.coeff k * algebraMap (MvPolynomial (Fin r) w340002) L h = algebraMap (MvPolynomial (Fin r) w340002) L (MvPolynomial.map (algebraMap ℚ w340002) p) := by
    intro j
    have hl : (f j).map (algebraMap (w297251 t) ℂ) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := w639332 j k
      refine ⟨IsLocalization.mk' L (MvPolynomial.map (algebraMap ℚ w340002) p) (⟨h, Submonoid.mem_powers h⟩ : M), ?_⟩
      have e1 := congrArg ι (IsLocalization.mk'_spec L (MvPolynomial.map (algebraMap ℚ w340002) p)
        (⟨h, Submonoid.mem_powers h⟩ : M))
      simp only [map_mul, hι, w544393, w271731] at e1
      rw [← hp] at e1
      rw [coeff_map]
      exact mul_right_cancel₀ w846707 e1
    obtain ⟨q, hqm, w146431, w368399⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((w295639 j).map _)
    refine ⟨q, w368399, by rw [w146431, (w295639 j).natDegree_map], hqm, fun k => ?_⟩
    obtain ⟨p, hp⟩ := w639332 j k
    refine ⟨p, w454428 ?_⟩
    simp only [map_mul, hι, w544393, w271731]
    rw [← hp, ← coeff_map, hqm, coeff_map]
    rfl
  choose qs w368399 w577688 w157193 w901978 using hlift
  have hint : ∀ j, IsIntegral L (z j) := by
    intro j
    refine ⟨qs j, w368399 j, ?_⟩
    change eval₂ ι (z j) (qs j) = 0
    rw [← eval_map, w157193 j, eval_map, ← aeval_def]
    exact w432456 j
  let A : Subalgebra L ℂ := Algebra.adjoin L (Set.range z)
  haveI : Algebra.IsIntegral L A := Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  have w937457 : Function.Injective (algebraMap L A) := fun l l' e =>
    w454428 (congrArg Subtype.val e)
  have w398641 : Function.Surjective φ := fun q => ⟨algebraMap (MvPolynomial (Fin r) w340002) L (MvPolynomial.C q), by
    rw [hφ]; simp [w129223]⟩
  haveI hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ w398641
  obtain ⟨Q, w703124, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 w937457]; exact bot_le)
  haveI := w703124
  let w430135 : w340002 →+* L := (algebraMap (MvPolynomial (Fin r) w340002) L).comp MvPolynomial.C
  have hφc : ∀ q, φ (w430135 q) = q := fun q => by
    change φ (algebraMap (MvPolynomial (Fin r) w340002) L (MvPolynomial.C q)) = q
    rw [hφ]; simp [w129223]
  let ψ : w340002 →+* A ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap L A).comp w430135)
  have w143316 : ∀ l : L, Ideal.Quotient.mk Q (algebraMap L A l) = ψ (φ l) := by
    intro l
    change _ = Ideal.Quotient.mk Q (algebraMap L A (w430135 (φ l)))
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, ← Ideal.under_def, hQ, RingHom.mem_ker, map_sub, hφc, sub_self]
  letI : Algebra w340002 (A ⧸ Q) := ψ.toAlgebra
  haveI : Algebra.IsIntegral w340002 (A ⧸ Q) := ⟨fun u => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp, w710571⟩ := Algebra.IsIntegral.isIntegral (R := L) v
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hc : (algebraMap w340002 (A ⧸ Q)).comp φ = (Ideal.Quotient.mk Q).comp (algebraMap L A) :=
      RingHom.ext fun l => (w143316 l).symm
    rw [eval₂_map, hc, ← hom_eval₂, w710571, map_zero]⟩
  have hbij : Function.Bijective ψ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := w340002)
  let e := RingEquiv.ofBijective ψ hbij
  let s : A →+* w340002 := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ u, ψ (s u) = Ideal.Quotient.mk Q u := fun u => e.apply_symm_apply _
  have hsL : ∀ l, s (algebraMap L A l) = φ l := fun l => hbij.1 (by rw [hs, w143316])
  let w210557 : Fin n → A := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨fun j => s (w210557 j), fun j => ?_, fun P hP => ?_⟩
  ·
    have w333658 : aeval (w210557 j) (qs j) = 0 := by
      apply Subtype.val_injective
      change A.val (aeval (w210557 j) (qs j)) = 0
      rw [← aeval_algHom_apply]
      change eval₂ ι (z j) (qs j) = 0
      rw [← eval_map, w157193 j, eval_map, ← aeval_def]
      exact w432456 j
    have w922698 : ((qs j).map φ).eval (s (w210557 j)) = 0 := by
      have w694113 := congrArg s w333658
      rw [map_zero, aeval_def, hom_eval₂, show s.comp (algebraMap L A) = φ from RingHom.ext hsL] at w694113
      rw [eval_map]
      exact w694113
    have hl : (qs j).map φ ∈ Polynomial.lifts (algebraMap ℚ w340002) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := w901978 j k
      have e1 := congrArg φ hp
      simp only [map_mul, hφ, h_def, w017389] at e1
      refine ⟨MvPolynomial.eval a p / MvPolynomial.eval a hq, ?_⟩
      rw [coeff_map, map_div₀, ← e1, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨g, hgm, hgd, w020727⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((w368399 j).map φ)
    refine ⟨g, w020727, by rw [hgd, (w368399 j).natDegree_map, w577688 j], ?_⟩
    rw [show ((s (w210557 j) : w340002) : ℂ) = algebraMap w340002 ℂ (s (w210557 j)) from rfl, aeval_algebraMap_apply,
      aeval_def, ← eval_map, hgm, w922698, map_zero]
  ·
    let w929975 : w340002 →+* A := (algebraMap L A).comp w430135
    let v : Fin r ⊕ Fin n → A :=
      Sum.elim (fun i => algebraMap L A (algebraMap (MvPolynomial (Fin r) w340002) L (MvPolynomial.X i))) w210557
    have e0 : MvPolynomial.eval₂ w929975 v P = 0 := by
      apply Subtype.val_injective
      change A.val.toRingHom (MvPolynomial.eval₂ w929975 v P) = 0
      rw [MvPolynomial.eval₂_comp_left, ← hP, MvPolynomial.aeval_def]
      congr 1
      · ext q
        change ι (algebraMap (MvPolynomial (Fin r) w340002) L (MvPolynomial.C q)) = _
        rw [hι]
        simp [w674759]
      · funext i
        cases i with
        | inl i =>
          change ι (algebraMap (MvPolynomial (Fin r) w340002) L (MvPolynomial.X i)) = _
          rw [hι]
          simp [w674759]
        | inr j => rfl
    have e1 := congrArg s e0
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e1
    have w890153 : s.comp w929975 = RingHom.id w340002 := RingHom.ext fun q => by
      change s (algebraMap L A (w430135 q)) = q
      rw [hsL, hφc]
    rw [w890153] at e1
    have e2 := congrArg (algebraMap w340002 ℂ) e1
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e2
    rw [← e2, MvPolynomial.aeval_def]
    congr 1
    funext i
    cases i with
    | inl i =>
      change ((a i : ℚ) : ℂ) = algebraMap w340002 ℂ (s (algebraMap L A (algebraMap (MvPolynomial (Fin r) w340002) L (MvPolynomial.X i))))
      rw [hsL, hφ]
      simp [w129223]
    | inr j => rfl

def w687845 (r : ℕ) (b : ℚ[X]) : MvPolynomial (Fin r ⊕ Fin 3) w340002 :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr 0)) (b.map (algebraMap ℚ w340002)) *
    MvPolynomial.X (Sum.inr 2) - 1

theorem w852733 (b : ℚ[X]) (v : Fin r ⊕ Fin 3 → ℂ) :
    MvPolynomial.aeval v (w687845 r b) = aeval (v (Sum.inr 0)) b * v (Sum.inr 2) - 1 := by
  rw [w687845, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]

end

end w099071.C.w822013

namespace w099071.C

open Polynomial

theorem w063494 : w790561 := by
  intro r t ht m x y hx hy hdx hdy b hb
  classical
  have w802162 := w822013.w495067 t ht
  set w : ℂ := (aeval x b)⁻¹ with w032782
  have hxi : IsIntegral (w297251 t) x := hx.isIntegral
  have hβ : IsAlgebraic (w297251 t) (aeval x b) := by
    rw [← Polynomial.aeval_map_algebraMap (w297251 t)]
    exact (adjoin_le_integralClosure hxi (Polynomial.aeval_mem_adjoin_singleton _ x)).isAlgebraic
  have hw : IsAlgebraic (w297251 t) w := hβ.inv
  let z : Fin 3 → ℂ := ![x, y, w]
  have hz : ∀ j, IsIntegral (w297251 t) (z j) := by
    intro j
    fin_cases j
    · exact hxi
    · exact hy.isIntegral
    · exact hw.isIntegral
  let f : Fin 3 → (w297251 t)[X] := fun j => minpoly (w297251 t) (z j)
  obtain ⟨hq, w846707, hS⟩ := w822013.w953023 t
    (Finset.univ.biUnion fun j => (Finset.range ((f j).natDegree + 1)).image (f j).coeff)
  obtain ⟨a, ha0⟩ := w822013.v950857 t hq w846707
  have w639332 : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
    intro j k
    by_cases hk : k ≤ (f j).natDegree
    · exact hS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
      simp
  obtain ⟨z', w795580, hP⟩ := w822013.v537254 t w802162 hq a w846707 ha0 z f
    (fun j => minpoly.monic (hz j)) (fun j => minpoly.aeval _ _) w639332
  have w237745 : ∀ j, (minpoly ℚ (z' j : ℂ)).natDegree ≤ (f j).natDegree := by
    intro j
    obtain ⟨g, w020727, hgd, hg0⟩ := w795580 j
    rw [← hgd]
    exact natDegree_le_natDegree (minpoly.min ℚ _ w020727 hg0)
  refine ⟨a, z' 0, z' 1, ?_, (w237745 0).trans hdx, (w237745 1).trans hdy, fun P hP0 => ?_⟩
  · intro w055743
    have e := hP (w822013.w687845 r b) (by
      rw [w822013.w852733]
      simp [z, w, hb])
    rw [w822013.w852733] at e
    simp [w055743] at e
  · have w573381 : Sum.elim t z ∘ Sum.map id Fin.castSucc = Sum.elim t ![x, y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have hv' : (Sum.elim (fun i => ((a i : ℚ) : ℂ)) fun j => (z' j : ℂ)) ∘ Sum.map id Fin.castSucc =
        Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(z' 0 : ℂ), (z' 1 : ℂ)] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have e := hP (MvPolynomial.rename (Sum.map id Fin.castSucc) P)
      (by rw [MvPolynomial.aeval_rename, w573381]; exact hP0)
    rwa [MvPolynomial.aeval_rename, hv'] at e

theorem w505121 : w053420 := w557536 w063494

end w099071.C
