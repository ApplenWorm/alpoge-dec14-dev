import P.M83199

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119

private lemma w200295 {σ L : Type} [CommRing L]
    (A B : MvPolynomial σ L) :
    homogeneousComponent (A.totalDegree + B.totalDegree) (A * B) =
      homogeneousComponent A.totalDegree A * homogeneousComponent B.totalDegree B := by
  classical
  have key : ∀ i ∈ Finset.range (A.totalDegree + 1), ∀ j ∈ Finset.range (B.totalDegree + 1),
      homogeneousComponent (A.totalDegree + B.totalDegree)
          (homogeneousComponent i A * homogeneousComponent j B) =
        if i = A.totalDegree ∧ j = B.totalDegree then
          homogeneousComponent A.totalDegree A * homogeneousComponent B.totalDegree B else 0 := by
    intro i hi j hj
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      ((homogeneousComponent_isHomogeneous i A).mul (homogeneousComponent_isHomogeneous j B)))]
    simp only [Finset.mem_range] at hi hj
    by_cases h : i = A.totalDegree ∧ j = B.totalDegree
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : ¬(A.totalDegree + B.totalDegree = i + j) := by omega
      simp only [h, h', ↓reduceIte]
  have hAB : A * B = (∑ i ∈ Finset.range (A.totalDegree + 1), homogeneousComponent i A) *
      ∑ j ∈ Finset.range (B.totalDegree + 1), homogeneousComponent j B := by
    rw [sum_homogeneousComponent, sum_homogeneousComponent]
  rw [hAB, Finset.sum_mul_sum, map_sum]
  rw [Finset.sum_congr rfl fun i hi => (map_sum _ _ _).trans
    (Finset.sum_congr rfl fun j hj => key i hi j hj)]
  simp [ite_and, Finset.sum_ite_eq']

private lemma w326026 {L : Type} [Field L]
    (meet : ∀ (a b : ℕ) (G H : MvPolynomial (Fin 3) L), 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0)
    {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ) (hδ : 0 < δ) (h0 : G ≠ 0)
    (hsmooth : ∀ x : Fin 3 → L, eval x G = 0 → (∀ i, eval x (pderiv i G) = 0) → x = 0) :
    Irreducible G := by
  classical
  have w795580 : G.totalDegree = δ := hG.totalDegree h0
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨v, w573381⟩ := hu.exists_right_inv
    have w961853 : v ≠ 0 := by rintro rfl; simp at w573381
    have := totalDegree_mul_of_isDomain h0 w961853
    rw [w573381, totalDegree_one] at this
    omega
  · have w671926 : A ≠ 0 := by rintro rfl; simp_all
    have hB0 : B ≠ 0 := by rintro rfl; simp_all
    have hsum : A.totalDegree   + B.totalDegree = δ := by
      rw [← w795580, hAB, totalDegree_mul_of_isDomain w671926 hB0]
    have w841299 : ∀ P : MvPolynomial (Fin 3) L, P ≠ 0 → P.totalDegree = 0 → IsUnit P := by
      intro P hP hd
      rw [totalDegree_eq_zero_iff_eq_C.mp hd] at hP ⊢
      exact (Ne.isUnit fun h => hP (by rw [h, C_0])).map C
    by_contra w713276
    push Not at w713276
    have ha : 0 < A.totalDegree := Nat.pos_of_ne_zero fun h => w713276.1 (w841299 A w671926 h)
    have hb : 0 < B.totalDegree := Nat.pos_of_ne_zero fun h => w713276.2 (w841299 B hB0 h)
    have w453590 : G = homogeneousComponent A.totalDegree A * homogeneousComponent B.totalDegree B := by
      rw [← w200295, ← hAB, hsum,
        homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hG)]
      simp
    obtain ⟨x, hx0, hxA, hxB⟩ := meet _ _ _ _ ha hb (homogeneousComponent_isHomogeneous _ A)
      (homogeneousComponent_isHomogeneous _ B)
    refine hx0 (hsmooth x (by rw [w453590, eval_mul, hxA, zero_mul]) fun i => ?_)
    rw [w453590, Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval_add, eval_mul, eval_mul, hxA,
      hxB, zero_mul, zero_mul, add_zero]

private lemma w035305 {R : Type} [CommRing R] {δ : ℕ} {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (h1 : G.coeff (Finsupp.single 0 δ) = 1) :
    (finSuccEquiv R 2 G).Monic := by
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one δ ?_ ?_
  · rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree G 0).trans hG.totalDegree_le
  · ext m
    rw [finSuccEquiv_coeff_coeff]
    by_cases hm : m = 0
    · subst hm
      have : Finsupp.cons δ (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 δ := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      simp [this, h1]
    · have hd : (Finsupp.cons δ m).degree ≠ δ := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
        simp only [Finsupp.cons_zero, Finsupp.cons_succ]
        intro h
        apply hm
        ext j
        have : ∑ i : Fin 2, m i = 0 := by omega
        simpa using (Finset.sum_eq_zero_iff.mp this) j (Finset.mem_univ j)
      simp [hG.coeff_eq_zero hd, coeff_one, Ne.symm hm]

private lemma w451132 {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) {g h : Polynomial A} (hg : g.Monic) (hd : g.map f ∣ h.map f) :
    g ∣ h := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg]
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hg.map f), ← Polynomial.map_modByMonic f hg] at hd
  exact Polynomial.map_injective f hf (by simpa using hd)

private lemma v567804 {L : Type} [Field L] {k : ℕ} {Q : MvPolynomial (Fin 2) L}
    (hQ : Q.IsHomogeneous k) (h : aeval ![(HahnSeries.single 1 1 : L⸨X⸩), 1] Q = 0) : Q = 0 := by
  have hp : (aeval ![Polynomial.X, 1] Q).homogenize k = Q :=
    Polynomial.homogenize_eq_of_isHomogeneous hQ rfl
  have w428092 : aeval ![(HahnSeries.single 1 1 : L⸨X⸩), 1] Q =
      algebraMap (Polynomial L) L⸨X⸩ (aeval ![Polynomial.X, 1] Q) := by
    rw [aeval_def, aeval_def, hom_eval₂]
    congr 1
    · ext a m
      simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply']
      congr 2
      rw [Polynomial.algebraMap_eq, show algebraMap (Polynomial L) (PowerSeries L) (Polynomial.C a) =
        PowerSeries.C a from Polynomial.coe_C a]
      rfl
    · funext i
      fin_cases i <;> simp
  rw [w428092, ← map_zero (algebraMap (Polynomial L) L⸨X⸩)] at h
  rw [← hp, Polynomial.algebraMap_hahnSeries_injective ℤ h, Polynomial.homogenize_zero]

private lemma w527895 {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (X : Fin 3 → R⸨X⸩) (P : MvPolynomial (Fin 3) R) :
    aeval (fun i => (X i).map φ) (map φ P) = (aeval X P).map φ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    ext m
    simp only [map_C, aeval_C]
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply']
    simp [HahnSeries.coeff_single, apply_ite φ]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ext m
    simp
  | mul_X p i hp =>
    simp only [map_mul, map_X, aeval_X, hp]
    exact (HahnSeries.map_mul (φ : R →ₙ+* L)).symm

private lemma w067609 {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (P : MvPolynomial (Fin 3) R) :
    (finSuccEquiv R 2 P).map (map φ) = finSuccEquiv L 2 (map φ P) := by
  have : (Polynomial.mapRingHom (map φ)).comp (finSuccEquiv R 2).toAlgHom.toRingHom =
      (finSuccEquiv L 2).toAlgHom.toRingHom.comp (map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hR := (finSuccEquiv R 2).commutes r
      have hL := (finSuccEquiv L 2).commutes (φ r)
      rw [MvPolynomial.algebraMap_eq] at hR hL
      simp [hR, hL, Polynomial.algebraMap_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  exact RingHom.congr_fun this P

private lemma w840867 {L : Type} [CommRing L] (p : MvPolynomial (Fin 2) L) :
    finSuccEquiv L 2 (rename Fin.succ p) = Polynomial.C p := by
  have : ((finSuccEquiv L 2).toAlgHom.comp (rename Fin.succ)) =
      (Polynomial.CAlgHom : MvPolynomial (Fin 2) L →ₐ[L] Polynomial (MvPolynomial (Fin 2) L)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [finSuccEquiv_X_succ]
  exact congrArg (fun f => f p) this

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma w422060 {L : Type} [Field L] {δ n : ℕ}
    {G H : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ) (hH : H.IsHomogeneous n)
    (hirr : Irreducible G) (h1 : G.coeff (Finsupp.single 0 δ) = 1) (Y : Fin 3 → L⸨X⸩)
    (w722820 : Y 1 = HahnSeries.single 1 1) (w594193 : Y 2 = 1) (w937673 : aeval Y G = 0)
    (w110671 : aeval Y H = 0) :
    (finSuccEquiv L 2 G).map (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))) ∣
      (finSuccEquiv L 2 H).map (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))) := by
  classical
  set A := MvPolynomial (Fin 2) L
  set F := FractionRing A
  set e := finSuccEquiv L 2
  have w295639 : (e G).Monic := w035305 hG h1
  have w172587 : Irreducible (e G) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hirr
  have w523386 : Irreducible ((e G).map (algebraMap A F)) :=
    w295639.irreducible_iff_irreducible_map_fraction_map.mp w172587
  by_contra hnd
  obtain ⟨a, b, hab⟩ : IsCoprime ((e G).map (algebraMap A F)) ((e H).map (algebraMap A F)) := by
    rwa [w523386.dvd_iff_not_isCoprime, not_not] at hnd
  obtain ⟨w015032, w069416, hda⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) a
  obtain ⟨w271599, w550498, hdb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) b
  set a' := IsLocalization.integerNormalization (nonZeroDivisors A) a
  set b' := IsLocalization.integerNormalization (nonZeroDivisors A) b
  set c : A := w015032 * w271599
  have hc : c ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero w069416) (nonZeroDivisors.ne_zero w550498)
  have hrel : Polynomial.C w271599 * a' * e G + Polynomial.C w015032 * b' * e H =
      Polynomial.C c := by
    apply Polynomial.map_injective (algebraMap A F) (IsFractionRing.injective A F)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hda, hdb, c, map_mul,
      Algebra.smul_def, Polynomial.algebraMap_apply]
    linear_combination (Polynomial.C (algebraMap A F w015032) * Polynomial.C (algebraMap A F w271599)) * hab
  have hmem : rename Fin.succ c ∈ Ideal.span {G, H} := by
    have : rename Fin.succ c = e.symm (Polynomial.C w271599 * a') * G +
        e.symm (Polynomial.C w015032 * b') * H := by
      apply e.injective
      rw [w840867, ← hrel]
      simp only [map_add, map_mul, AlgEquiv.apply_symm_apply]
    rw [this, Ideal.mem_span_pair]
    exact ⟨_, _, rfl⟩
  have hI : (Ideal.span {G, H}).IsHomogeneous (homogeneousSubmodule (Fin 3) L) := by
    apply Ideal.homogeneous_span
    rintro x (rfl | rfl)
    · exact ⟨δ, (mem_homogeneousSubmodule δ _).mpr hG⟩
    · exact ⟨n, (mem_homogeneousSubmodule n _).mpr hH⟩
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k c ≠ 0 := by
    by_contra! h
    apply hc
    rw [← sum_homogeneousComponent c]
    exact Finset.sum_eq_zero fun i _ => h i
  have hq := homogeneousComponent_mem_of_mem hI hmem k
  rw [← rename_homogeneousComponent] at hq
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hq
  have w579418 : aeval Y (rename Fin.succ (homogeneousComponent k c)) = 0 := by
    rw [← huv]
    simp [w937673, w110671]
  have w502759 : (Y ∘ Fin.succ) = ![(HahnSeries.single 1 1 : L⸨X⸩), 1] := by
    funext i
    fin_cases i <;> simp [w722820, w594193]
  rw [aeval_rename, w502759] at w579418
  exact hk (v567804 (homogeneousComponent_isHomogeneous k c) w579418)

theorem w528238 : w297157 := by
  intro w596973 δ R _ _ G X hpos n H hH w674471
  obtain ⟨hG, w387345, h1, w966046, hX1, ρ, w751357⟩ := hpos
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · have w417284 : G = 1 := by
      rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hG.totalDegree_le)]
      simpa using congrArg C h1
    simp [w417284]
  set K := FractionRing R
  set L := AlgebraicClosure K
  set φ : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have hφ : Function.Injective φ :=
    (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  set τ : Fin 3 ≃ Fin 3 := finRotate 3
  have hτ2 : τ 2 = 0 := by decide
  have w932139 : (map φ G).IsHomogeneous δ := hG.map φ
  have w088676 : (map φ G).coeff (Finsupp.single 2 δ) = 1 := by simp [coeff_map, h1]
  have hirr : Irreducible (map φ G) := by
    refine w326026 (w596973 L).1 w932139 hδ (fun h => by simp [h] at w088676) fun x hx hd => ?_
    refine w387345 L φ x (by simpa [eval_map] using hx) fun i => ?_
    simpa [pderiv_map, eval_map] using hd i
  have w820398 : Irreducible (rename τ (map φ G)) :=
    (MulEquiv.irreducible_iff (renameEquiv L τ).toMulEquiv).mpr hirr
  have w860464 : (rename τ (map φ G)).coeff (Finsupp.single 0 δ) = 1 := by
    rw [← hτ2, ← Finsupp.mapDomain_single, coeff_rename_mapDomain _ τ.injective, w088676]
  set Y : Fin 3 → L⸨X⸩ := fun i => (X (τ.symm i)).map φ
  have w615822 : (fun i => Y (τ i)) = fun i => (X i).map φ := by
    funext i; simp [Y]
  have w722820 : Y 1 = HahnSeries.single 1 1 := by
    have : τ.symm 1 = 0 := by decide
    simp only [Y, this, w966046]
    ext m
    simp [HahnSeries.coeff_single, apply_ite φ]
  have w594193 : Y 2 = 1 := by
    have : τ.symm 2 = 1 := by decide
    simp only [Y, this, hX1]
    ext m
    simp [HahnSeries.coeff_one, apply_ite φ]
  have w937673 : aeval Y (rename τ (map φ G)) = 0 := by
    rw [aeval_rename, Function.comp_def, w615822, w527895, w751357.1]
    ext m; simp
  have w110671 : aeval Y (rename τ (map φ H)) = 0 := by
    rw [aeval_rename, Function.comp_def, w615822, w527895, w674471]
    ext m; simp
  have hdvd := w422060 (w932139.rename_isHomogeneous) ((hH.map φ).rename_isHomogeneous)
    w820398 w860464 Y w722820 w594193 w937673 w110671
  set A := MvPolynomial (Fin 2) L
  set ι : MvPolynomial (Fin 2) R →+* FractionRing A :=
    (algebraMap A (FractionRing A)).comp (MvPolynomial.map φ)
  have hι : Function.Injective ι :=
    (IsFractionRing.injective A (FractionRing A)).comp (map_injective φ hφ)
  have w295639 : (finSuccEquiv R 2 (rename τ G)).Monic := by
    refine w035305 hG.rename_isHomogeneous ?_
    rw [← hτ2, ← Finsupp.mapDomain_single, coeff_rename_mapDomain _ τ.injective, h1]
  have key : finSuccEquiv R 2 (rename τ G) ∣ finSuccEquiv R 2 (rename τ H) := by
    refine w451132 hι w295639 ?_
    have e := fun P : MvPolynomial (Fin 3) R => (Polynomial.map_map (MvPolynomial.map φ)
      (algebraMap A (FractionRing A)) (finSuccEquiv R 2 P)).symm
    rw [e, e, w067609, w067609, map_rename, map_rename]
    exact hdvd
  have w415429 := map_dvd (rename τ.symm) (map_dvd (finSuccEquiv R 2).symm key)
  simpa [rename_rename] using w415429

end w439130.w705092.w151119
