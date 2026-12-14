import Mathlib
import P.M45081
import P.M81309
import P.M59705
import P.M92771
import P.M60137
import P.M93007
import P.M04305
import P.M28102

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L.w799779

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section w943908

theorem w857163 (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem w956781 (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have w694113 : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [w694113, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem w523445 {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem w055156 {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (w573381 : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have w152520 : H ≠ 0 := w956781 G hG _ (w523445 hl)
  have w878389 : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← w573381, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, w152520, w878389⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ w878389) w152520).trans (w857163 G _)

end w943908

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem w263258 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem w881268 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (w308160 : l ≠ 0)
    (w239942 : l ≠ 1) (T : (w651222 l).toAffine.Point) (n : ℕ) (hn : 0 < n) (w517172 : n • T = 0) (hT : T ≠ 0) :
    V.valuation (w972207 T) ≤ max 1 (V.valuation l) := by
  have h := w733392.C.w215429 E V.ValueGroup V.valuation l w308160 w239942 T n hn w517172 hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := w263258 V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem w566760 (V : ValuationSubring E) {l : E} (w965019 : l ∈ V) (T : (w651222 l).toAffine.Point)
    (hx : w972207 T ∈ V) : w733392.V.w281531 T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [w651222, v150566, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) w965019))
        (pow_mem hxV 2))) (mul_mem w965019 hxV)
    have w573381 := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at w573381
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 w573381)

end Int

section Main

theorem w370726 {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem w519352 {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 w079641 : Ω} (h : l1 = w079641)
    (w308160 : w079641 ≠ 0) (w239942 : w079641 ≠ 1) (C1 w154629 : AddSubgroup (w651222 l1).toAffine.Point) [Finite C1]
    (w254759 : w154629 ≤ C1) (w074002 : (w651222 w079641).toAffine.Point) [Finite (AddSubgroup.zmultiples w074002)]
    (w537030 : AddSubgroup (w651222 w079641).toAffine.Point) (w574193 : w537030 ≤ AddSubgroup.zmultiples w074002)
    (w472461 : v121985 l1 C1 = v121985 w079641 (AddSubgroup.zmultiples w074002))
    (w863052 : w219778 l1 C1 = w219778 w079641 (AddSubgroup.zmultiples w074002))
    (hc : Nat.card w154629 = Nat.card w537030) :
    w962158 l1 C1 = w962158 w079641 (AddSubgroup.zmultiples w074002) ∧ w962158 l1 w154629 = w962158 w079641 w537030 := by
  subst h
  have hC := w733392.V.w854282 Ω l1 w308160 w239942 C1 (AddSubgroup.zmultiples w074002) w472461 w863052
  subst hC
  exact ⟨rfl, by rw [w077477 w074002 w154629 w537030 w254759 w574193 hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem w607909 {l : E} (w308160 : l ≠ 0) : 2 • v994369 l w308160 = 0 := by
  have hneg : -v994369 l w308160 = v994369 l w308160 := by
    rw [v994369, Point.neg_some]
    congr 1
    simp [negY, w651222]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w250647 {l : E} (hl : Transcendental F l) (T : (w651222 l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (w595136 : 0 < N) (w404670 : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, w972207 T, w733392.V.w281531 T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, w219778 l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have w308160 := w446046 hl
  have w239942 := w883205 hl
  set C := AddSubgroup.zmultiples T with w517777
  have w690640 : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, w595136, w690640⟩).finite_zmultiples
  have w486666 : v121985 l C = N := by rw [v121985, Nat.card_zmultiples, hN]
  obtain ⟨G2, w688451, w469865, w291978⟩ := hG 2 (by decide)
  obtain ⟨w792351, w626430, w999239, w677075⟩ := hG 3 (by decide)
  obtain ⟨w172155, w394784, w780940, w085552⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := w055156 hl G2 w688451 _ w291978
  obtain ⟨-, w698407⟩ := w055156 hl w792351 w626430 _ w677075
  obtain ⟨-, w998493⟩ := w055156 hl w172155 w394784 _ w085552
  set w146112 : IntermediateField F⟮l⟯ E := F⟮l⟯⟮w219778 l C 2⟯ ⊔ F⟮l⟯⟮w219778 l C 3⟯ ⊔ F⟮l⟯⟮w219778 l C 4⟯ with w164261
  have hδ : Module.finrank F⟮l⟯ w146112 ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans w469865) (w698407.trans w999239)) (w998493.trans w780940)
      _ = M ^ 3 := by ring
  have w110375 : l ∈ w146112 := by
    have := w146112.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have w821895 : ∀ i, w219778 l C i ∈ w146112 := by
    intro i
    fin_cases i
    · simpa [w219778] using w110375
    · simp only [w219778, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) w110375) (sub_mem w110375 (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮w219778 l C 2⟯ ≤ w146112) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮w219778 l C 3⟯ ≤ w146112) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮w219778 l C 4⟯ ≤ w146112) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → w972207 T ∈ V := by
    intro V hF w965019
    have h := w881268 V hF w308160 w239942 T N w595136 w690640 w404670
    rw [max_eq_left ((V.valuation_le_one_iff l).2 w965019)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (w972207 T) := (w566315 hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (w733392.V.w281531 T) :=
    (w566315 fun V hF w965019 => w566760 V w965019 T (hxV V hF w965019)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({w972207 T, w733392.V.w281531 T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({w972207 T, w733392.V.w281531 T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, w837908, hw, w398848⟩ := w610274 hl hfin
  obtain ⟨z, hz⟩ := v013988 (w := w) w308160
  have w333658 : 0 < z := by rw [hz] at w398848; exact_mod_cast w398848
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg w333658.le]
  have w955185 : 0 < wl := by omega
  obtain ⟨e, he0, w107972, π, w485110, w452736, hπ⟩ := w018170 hw hwl w955185 w146112
  have hdesc : ∀ C0 : AddSubgroup (w651222 l).toAffine.Point, C0 ≤ C →
      ∀ i, (w962158 l C).coeff i ∈ w146112 ∧ (w962158 l C0).coeff i ∈ w146112 := by
    intro C0 w819175 i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let w884126 : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      w146112.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨w255906, w337739, w768017⟩ := w733392.C.w082847 E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) w819175
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ w884126.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ w146112 := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ w884126 := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup w884126, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, w754174⟩ := (IntermediateField.mem_map w146112).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using w754174)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ w884126.fixingSubgroup →
        ((w962158 l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (w962158 l C).map ι ∧
        ((w962158 l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (w962158 l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ w146112, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map w146112).2 ⟨z, hz, rfl⟩)
      obtain ⟨w499361, w460497, w312478⟩ := w733392.C.w082847 (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have w644470 : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l w110375
      have w730687 : ι l ≠ 0 := (map_ne_zero ι).2 w308160
      have w509252 : ι l ≠ 1 := fun h => w239942 (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map w255906) := w370726 C w255906
      haveI : Finite ((C.map w255906).map w499361) := w370726 _ w499361
      haveI : Finite (C0.map w255906) := w370726 C0 w255906
      haveI : Finite ((C0.map w255906).map w499361) := w370726 _ w499361
      have w166039 : C.map w255906 = AddSubgroup.zmultiples (w255906 T) := AddMonoidHom.map_zmultiples w255906 T
      haveI : Finite (AddSubgroup.zmultiples (w255906 T)) := w166039 ▸ w370726 C w255906
      have w472461 : v121985 ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map w255906).map w499361) =
          v121985 (ι l) (AddSubgroup.zmultiples (w255906 T)) := by
        rw [w732177 _ _ w499361 w460497, w166039]
      have w863052 : w219778 ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map w255906).map w499361) =
          w219778 (ι l) (AddSubgroup.zmultiples (w255906 T)) := by
        funext i
        rw [w586101 _ _ w499361 w312478 w460497, ← w166039, w586101 _ _ w255906 w768017 w337739]
        exact hfix _ (w821895 i)
      have hcard : Nat.card ((C0.map w255906).map w499361) = Nat.card (C0.map w255906) :=
        AddSubgroup.card_map_of_injective w460497
      obtain ⟨h1, h2⟩ := w519352 w644470 w730687 w509252 ((C.map w255906).map w499361) ((C0.map w255906).map w499361)
        (AddSubgroup.map_mono (AddSubgroup.map_mono w819175)) (w255906 T) (C0.map w255906)
        (w166039 ▸ AddSubgroup.map_mono w819175) w472461 w863052 hcard
      rw [← w166039, w704602 _ _ w499361 w312478 w460497, w704602 _ _ w255906 w768017 w337739] at h1
      rw [w704602 _ _ w499361 w312478 w460497, w704602 _ _ w255906 w768017 w337739] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have w134576 : w (2 * (v121985 l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 w595136.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [w486666]; exact this
  obtain ⟨C0, w819175, w277179, hNe⟩ := w733392.C.w741249 E w l w308160 w239942 C w146112.toSubfield e wl w134576 hwl
    w955185 w110375 (fun i => (hdesc ⊥ bot_le i).1) w107972
  have w772266 : C0 ≤ C := fun T' hT' => ((w819175 T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) w772266
  set γ := w733392.V.w868153 l C0
  have w029894 : γ ∈ w146112 := w733392.C.w097859 E l w308160 w239942 C0 w277179 w146112.toSubfield w110375
    (fun i => (hdesc C0 w772266 i).2)
  have w569662 : w γ = v121985 l C0 • w l := w733392.C.w665541 E w l w308160 w239942 C0
    (fun T' hT' => ((w819175 T').1 hT'.1).2.resolve_left hT'.2)
  have w949209 : w γ = (((v121985 l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [w569662, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have w528902 : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at w949209; exact WithTop.top_ne_coe w949209
  have w458507 : γ = _ := w733392.C.w685552 E l w308160 w239942 C0 w277179
  have w254445 : ∀ T' ∈ w571884 l C0, T' + v994369 l w308160 ≠ 0 ∧ (2 * N) • (T' + v994369 l w308160) = 0 := by
    intro T' hT'
    have w256883 : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (w772266 hT'.1)
      rw [smul_comm, w690640, smul_zero]
    refine ⟨fun h => w277179 ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, w256883, smul_zero, zero_add, mul_comm, ← smul_smul, w607909, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine w566315 fun V hF w965019 => ?_
    have hxs : ∀ T' ∈ w571884 l C0, w972207 (T' + v994369 l w308160) ∈ V := by
      intro T' hT'
      have h := w881268 V hF w308160 w239942 _ (2 * N) hN2 (w254445 T' hT').2 (w254445 T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 w965019)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [w458507]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) w965019) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have w158765 : v150566 l ∈ V := by simpa [v150566] using neg_mem (add_mem (one_mem V) w965019)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) w158765) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine w566315 fun V hF w082096 => ?_
    have w889574 := (V.valuation_le_one_iff _).2 w082096
    have w728137 : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ w308160, map_one]
    have hxs : ∀ T' ∈ w571884 l C0, w972207 (T' + v994369 l w308160) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := w881268 V hF w308160 w239942 _ (2 * N) hN2 (w254445 T' hT').2 (w254445 T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (w972207 (T' + v994369 l w308160)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', w728137]
          · rw [max_eq_left h', one_mul]; exact w889574
    have w158765 : v150566 l * l⁻¹ ∈ V := by
      have : v150566 l * l⁻¹ = -(l⁻¹ + 1) := by rw [v150566]; field_simp
      rw [this]; exact neg_mem (add_mem w082096 (one_mem V))
    have w494229 := w501323 l C0
    have e2 : l⁻¹ ^ 2 * γ = (v121985 l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ w571884 l C0,
        (2 * (v150566 l * l⁻¹) * (w972207 (T' + v994369 l w308160) * l⁻¹) + 3 * (w972207 (T' + v994369 l w308160) * l⁻¹) ^ 2) := by
      rw [w458507, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) w082096) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) w158765) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := w159508 hl hw hwl w955185 γ w528902 hint hint' (v121985 l C0) w949209
  have w159613 : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ w146112 := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := w146112) ⟨γ, w029894⟩
    rwa [IntermediateField.minpoly_eq] at this
  have w500811 := w032563 hw hwl w955185 w146112 e he0 w107972 π w485110 w452736 hπ
  set δ := Module.finrank F⟮l⟯ w146112
  have hα' : v121985 l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = v121985 l C * e := by rw [w486666]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 :=   hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2     := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end w733392.L.w799779
