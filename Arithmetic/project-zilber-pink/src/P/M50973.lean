import Mathlib
import P.M01719
import P.M96322
import P.M29465
import P.M21818
import P.M96382
import P.M59705

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w689455

open Polynomial WeierstrassCurve.Affine w733392.F w733392.F.w273014

noncomputable section

section w908496

variable {K : Type} [Field K] [CharZero K]

local notation "w702044" => AlgebraicClosure K

theorem w677741 (W : WeierstrassCurve K) [W.IsElliptic] (l : w702044) (hl : w825720 W l) :
    ∃ fr : Frame W, fr.lam = l := by
  obtain ⟨w775528, w553929⟩ := hl
  have w347809 := congrArg WeierstrassCurve.b₂ w553929
  have w503436 := congrArg WeierstrassCurve.b₄ w553929
  have w515378 := congrArg WeierstrassCurve.b₆ w553929
  have hD := congrArg WeierstrassCurve.Δ w553929
  rw [WeierstrassCurve.variableChange_b₂,
    show (W.baseChange w702044).b₂ = algebraMap K w702044 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (w651222 l).b₂ = -4 * (1 + l) by simp [WeierstrassCurve.b₂, w651222, v150566]; ring] at w347809
  rw [WeierstrassCurve.variableChange_b₄,
    show (W.baseChange w702044).b₂ = algebraMap K w702044 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange w702044).b₄ = algebraMap K w702044 W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (w651222 l).b₄ = 2 * l by simp [WeierstrassCurve.b₄, w651222, v150566]] at w503436
  rw [WeierstrassCurve.variableChange_b₆,
    show (W.baseChange w702044).b₂ = algebraMap K w702044 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange w702044).b₄ = algebraMap K w702044 W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (W.baseChange w702044).b₆ = algebraMap K w702044 W.b₆ from WeierstrassCurve.map_b₆ ..,
    show (w651222 l).b₆ = 0 by simp [WeierstrassCurve.b₆, w651222, v150566]] at w515378
  rw [WeierstrassCurve.variableChange_Δ,
    show (W.baseChange w702044).Δ = algebraMap K w702044 W.Δ from WeierstrassCurve.map_Δ ..,
    show (w651222 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, w651222, v150566]; ring] at hD
  rw [Units.val_inv_eq_inv_val] at w347809 w503436 w515378 hD
  have hu : (w775528.u : w702044) ≠ 0 := Units.ne_zero _
  have hb2 : algebraMap K w702044 W.b₂ = -4 * (1 + l) * (w775528.u : w702044) ^ 2 - 12 * w775528.r := by
    field_simp at w347809; linear_combination w347809
  have w604278 : algebraMap K w702044 W.b₄ =
      2 * l * (w775528.u : w702044) ^ 4 - w775528.r * algebraMap K w702044 W.b₂ - 6 * w775528.r ^ 2 := by
    field_simp at w503436; linear_combination w503436
  have w535042 : algebraMap K w702044 W.b₆ = -(2 * w775528.r * algebraMap K w702044 W.b₄) -
      w775528.r ^ 2 * algebraMap K w702044 W.b₂ - 4 * w775528.r ^ 3 := by
    field_simp at w515378; linear_combination w515378
  have w221372 : algebraMap K w702044 W.Δ ≠ 0 :=
    (map_ne_zero (algebraMap K w702044)).mpr W.isUnit_Δ.ne_zero
  have w564942 : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    rw [← hD]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) w221372
  have w308160 : l ≠ 0 := fun h => w564942 (by rw [h]; ring)
  have w239942 : l - 1 ≠ 0 := fun h => w564942 (by rw [h]; ring)
  have hu2 : (w775528.u : w702044) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have w254759 : w775528.r ≠ w775528.r + (w775528.u : w702044) ^ 2 := fun h => hu2 (by linear_combination -h)
  have w574193 : w775528.r ≠ w775528.r + (w775528.u : w702044) ^ 2 * l :=
    fun h => mul_ne_zero hu2 w308160 (by linear_combination -h)
  have h12 : w775528.r + (w775528.u : w702044) ^ 2 ≠ w775528.r + (w775528.u : w702044) ^ 2 * l :=
    fun h => mul_ne_zero hu2 w239942 (by linear_combination -h)
  refine ⟨⟨![w775528.r, w775528.r + (w775528.u : w702044) ^ 2, w775528.r + (w775528.u : w702044) ^ 2 * l], (w775528.u : w702044), ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
    · linear_combination w535042 + 2 * (w775528.r - w775528.r) * w604278 + (w775528.r - w775528.r) ^ 2 * hb2
    · linear_combination w535042 + 2 * (w775528.u : w702044) ^ 2 * w604278 + ((w775528.u : w702044) ^ 2) ^ 2 * hb2
    · linear_combination w535042 + 2 * ((w775528.u : w702044) ^ 2 * l) * w604278 + ((w775528.u : w702044) ^ 2 * l) ^ 2 * hb2
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact w308160 h | exact w308160 h.symm | exact w239942 (sub_eq_zero.mpr h)
  · simp
  · simp [Frame.lam]

end w908496

theorem w733071 {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [IsAlgClosed E] (p : F[X]) (hp : p.natDegree ≤ 3) :
    Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) ≤ 6 := by
  have hsplit : (p.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap F E)).Splits := ⟨hsplit⟩
  have : p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet E)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := {}
  have h1 : Nat.card p.Gal = Module.finrank F p.SplittingField := IsGalois.card_aut_eq_finrank F _
  have h2 : Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) =
      Module.finrank F p.SplittingField :=
    (IsSplittingField.algEquiv (IntermediateField.adjoin F (p.rootSet E)) p).toLinearEquiv.finrank_eq
  have h3 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet E)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p E)
  have h4 : Nat.card (p.rootSet E) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le _ _).trans hp
  have h5 : Nat.card (Equiv.Perm (p.rootSet E)) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  omega

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "w702044" => AlgebraicClosure K

theorem w827998 : w157480 := fun K _ _ W _ fr => (w733392.C.w998465 K W fr).2.1

theorem w094212 {W : WeierstrassCurve K} (fr : Frame W) (x : w702044)
    (h : ∀ σ : w702044 ≃ₐ[K] w702044, (∀ i, σ (fr.e i) = fr.e i) → σ x = x) : x ∈ w646443 W := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (w646443 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (fun j => hσ _ (fr.w976230 j))

theorem w000118 {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ} {T : w300491 W} (hS : w192698 W N T)
    (fr : Frame W) (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i) (p : w702044[X])
    (hp : p.map (σ : w702044 →+* w702044) = p) :
    σ (∑ᶠ Q ∈ w571884 fr.lam (fr.w915899 N T N), p.eval (w972207 Q)) =
      ∑ᶠ Q ∈ w571884 fr.lam (fr.w915899 N T N), p.eval (w972207 Q) := by
  have hfin := w226995 w827998 hS fr (dvd_refl N)
  have e1 := AddEquiv.map_finsum_mem (σ : w702044 ≃+* w702044).toAddEquiv (fun Q => p.eval (w972207 Q)) hfin
  refine Eq.trans e1 ?_
  apply finsum_mem_eq_of_bijOn (conj σ (w481676 fr σ he)) (w566411 w827998 hS fr N σ he)
  intro Q _
  rw [w496453]
  have e2 : (σ : w702044 →+* w702044) (p.eval (w972207 Q)) = (p.map (σ : w702044 →+* w702044)).eval ((σ : w702044 →+* w702044) (w972207 Q)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hp] at e2
  exact e2

theorem w432131 : w733392.w556726.w891485.w580932 := by
  intro K _ _ W _ N l w068746 hst hN
  obtain ⟨T, hT, w940100⟩ := hst
  have hS : w192698 W N T := ⟨hN, hT, w940100⟩
  obtain ⟨fr, rfl⟩ := w677741 W l w068746
  have w736782 : Function.Injective (AddMonoidHom.mk' fr.v749107 (w827998 K W fr)) :=
    (w733392.C.w998465 K W fr).2.2.1
  have w005001 : addOrderOf (fr.v749107 T) = N := by
    rw [← hT]; exact addOrderOf_injective (AddMonoidHom.mk' fr.v749107 (w827998 K W fr)) w736782 T
  have w177481 : fr.w915899 N T N = AddSubgroup.zmultiples (fr.v749107 T) := by
    simp [Frame.w915899, Nat.div_self (by omega : 0 < N)]
  have w375141 : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ fr.lam = fr.lam →
      (f fr.lam).map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = f fr.lam := by
    intro σ hl; simp [f, hl]
  have w038255 : v379739 fr.lam (fr.w915899 N T N) ∈ w646443 W := by
    apply w094212 fr
    intro σ he
    exact w000118 hS fr σ he _ (by rw [← Polynomial.derivative_map, w375141 σ (w481676 fr σ he)])
  have w342257 : v405800 fr.lam (fr.w915899 N T N) ∈ w646443 W := by
    have e : v405800 fr.lam (fr.w915899 N T N) = ∑ᶠ Q ∈ w571884 fr.lam (fr.w915899 N T N),
        (C 2 * f fr.lam + X * derivative (f fr.lam)).eval (w972207 Q) := by
      unfold v405800; apply finsum_mem_congr rfl; intro Q _; simp
    rw [e]
    apply w094212 fr
    intro σ he
    exact w000118 hS fr σ he _ (by
      simp [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        w375141 σ (w481676 fr σ he), map_ofNat])

  set C0 := fr.w915899 N T N with w819175
  have hl : fr.lam ∈ w646443 W := fr.w467429.2
  have w083233 : ∀ n : ℕ, ((n : AlgebraicClosure K)) ∈ w646443 W := fun n => natCast_mem (w646443 W) n
  have h4 : (4 : AlgebraicClosure K) ∈ w646443 W := by exact_mod_cast w083233 4
  have h5 : (5 : AlgebraicClosure K) ∈ w646443 W := by exact_mod_cast w083233 5
  have h7 : (7 : AlgebraicClosure K) ∈ w646443 W := by exact_mod_cast w083233 7
  have w009678 : v150566 fr.lam ∈ w646443 W := by unfold v150566; exact neg_mem (add_mem (one_mem _) hl)
  have hc1 : fr.lam - 5 * v379739 fr.lam C0 ∈ w646443 W := sub_mem hl (mul_mem h5 w038255)
  have hc0 : -4 * v150566 fr.lam * v379739 fr.lam C0 - 7 * v405800 fr.lam C0 ∈ w646443 W :=
    sub_mem (mul_mem (mul_mem (neg_mem h4) w009678) w038255) (mul_mem h7 w342257)
  let w763547 : (w646443 W)[X] := X ^ 3 + C (⟨v150566 fr.lam, w009678⟩ : w646443 W) * X ^ 2 +
    C (⟨fr.lam - 5 * v379739 fr.lam C0, hc1⟩ : w646443 W) * X + C (⟨_, hc0⟩ : w646443 W)
  have w333139 : w763547.map (algebraMap (w646443 W) (AlgebraicClosure K)) = g fr.lam C0 := by
    simp [w763547, g]
  have w439753 : w763547.natDegree = 3 := by simp only [w763547]; compute_degree!
  have w186752 : w763547.Monic := by simp only [w763547]; monicity!
  have w114801 : w763547 ≠ 0 := w186752.ne_zero
  set P := g fr.lam C0 with w799076
  have w815787 : P.Monic := by rw [← w333139]; exact w186752.map _
  have hPdeg : P.natDegree = 3 := by rw [← w333139, Polynomial.natDegree_map, w439753]
  have w010114 : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = 3 := by rw [splits_iff_card_roots.mp w010114, hPdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hP : P = (X - C a) * ((X - C b) * (X - C c)) := by
    rw [Splits.eq_prod_roots_of_monic w010114 w815787, habc]
    simp

  let K1 : IntermediateField (w646443 W) (AlgebraicClosure K) := IntermediateField.adjoin (w646443 W) (w763547.rootSet (AlgebraicClosure K))
  have w432456 : ∀ x : AlgebraicClosure K, P.eval x = 0 → x ∈ K1 := by
    intro x hx
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨w114801, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, w333139]
    exact hx
  have ha : a ∈ K1 := w432456 a (by rw [hP]; simp)
  have hb : b ∈ K1 := w432456 b (by rw [hP]; simp)
  have hc : c ∈ K1 := w432456 c (by rw [hP]; simp)
  have w602044 : fr.lam ∈ K1 := IntermediateField.algebraMap_mem K1 (⟨fr.lam, hl⟩ : w646443 W)
  have hfd : FiniteDimensional (w646443 W) K1 := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨h0, h1⟩ := Polynomial.mem_rootSet.mp hx
    exact (IsAlgebraic.isIntegral ⟨w763547, h0, h1⟩)
  have w356686 : FiniteDimensional ℚ K1 := Module.Finite.trans (w646443 W) K1
  have hNF : NumberField K1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap (w646443 W) K1).injective
      to_finiteDimensional := w356686 }
  have w795580 : Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K := by
    have h1 := Module.finrank_mul_finrank ℚ (w646443 W) K1
    have h2 := w733392.F.w335404 K W
    have h3 := w733071 (E := AlgebraicClosure K) w763547 (le_of_eq w439753)
    rw [← h1]
    calc Module.finrank ℚ (w646443 W) * Module.finrank (w646443 W) K1 ≤ (6 * Module.finrank ℚ K) * 6 :=
          Nat.mul_le_mul h2 h3
      _ = 36 * Module.finrank ℚ K := by ring
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : AlgebraicClosure K →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure K)).toRingHom
  obtain ⟨m, w942979, hm⟩ := w733392.C.w082847 (AlgebraicClosure K) ℂ ι fr.lam
  have w617162 : Finite C0 := by
    rw [w177481]
    have hfo : IsOfFinAddOrder (fr.v749107 T) := addOrderOf_pos_iff.mp (by omega)
    exact hfo.finite_zmultiples
  obtain ⟨_, _, _, _, w435969⟩ := w733392.F.w984203 (AlgebraicClosure K) ℂ ι fr.lam m hm C0
  have w428092 : C0.map m = AddSubgroup.zmultiples (m (fr.v749107 T)) := by
    rw [w177481, AddMonoidHom.map_zmultiples]
  have w748669 : addOrderOf (m (fr.v749107 T)) = N := by
    rw [addOrderOf_injective m w942979, w005001]
  have w605702 := w733392.C.w129522 K W fr
  have w308160 : ι fr.lam ≠ 0 := (map_ne_zero ι).mpr w605702.1
  have w239942 : ι fr.lam ≠ 1 := fun h => w605702.2 (ι.injective (h.trans (map_one ι).symm))
  obtain ⟨Λ, w545927, w815039⟩ := w516596 (ι fr.lam) w308160 w239942 (m (fr.v749107 T)) N hN w748669
  refine ⟨ι, Λ, w545927, K1, inferInstance, hNF, ι.comp (algebraMap K1 (AlgebraicClosure K)),
    ⟨fr.lam, w602044⟩, ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], rfl, ?_, w795580⟩
  rw [w815039, ← w428092, w435969, ← w799076, hP]
  simp [Fin.prod_univ_three, Polynomial.map_mul, mul_assoc]

end Main

end

end w733392.w556726.w689455

namespace w733392.w556726

theorem w933924 : w733392.w556726.w891485.w580932 := w689455.w432131

end w733392.w556726
