module
public import P.M07693

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {ι : Type} [DecidableEq ι] {K : Type} [Field K]

private abbrev w286863 (y : ι) (K : Type) [Field K] : Type :=
  AlgebraicClosure (FractionRing (MvPolynomial {v // v ≠ y} K))

private def w783912 (y : ι) :
    MvPolynomial {v // v ≠ y} K →+* w286863 y K :=
  (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K)) (w286863 y K)).comp
    (algebraMap (MvPolynomial {v // v ≠ y} K) (FractionRing (MvPolynomial {v // v ≠ y} K)))

omit [DecidableEq ι] in
private lemma w174316 (y : ι) :
    Function.Injective (w783912 (K := K) y) := by
  unfold w783912
  rw [RingHom.coe_comp]
  exact (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K))
    (w286863 y K)).injective.comp (IsFractionRing.injective (MvPolynomial {v // v ≠ y} K) _)

private def w169608 (y : ι) : K →+* w286863 y K :=
  (w783912 y).comp C

private def w453937 (y : ι) : MvPolynomial ι K →+* Polynomial (w286863 y K) :=
  (Polynomial.mapRingHom (w783912 y)).comp
    ((optionEquivLeft K {v // v ≠ y}).toRingEquiv.toRingHom.comp
      (rename (Equiv.optionSubtypeNe y).symm).toRingHom)

private lemma w636126 (y : ι) : Function.Injective (w453937 (K := K) y) :=
  (Polynomial.map_injective _ (w174316 y)).comp
    ((optionEquivLeft K _).injective.comp (rename_injective _ (Equiv.injective _)))

private lemma w567943 (y : ι) (p : MvPolynomial ι K) :
    (w453937 y p).natDegree ≤ p.degreeOf y := by
  rw [degreeOf_eq_natDegree y p]
  exact Polynomial.natDegree_map_le

private lemma w674820 (y : ι) :
    w453937 y (X y : MvPolynomial ι K) = Polynomial.X := by
  simp [w453937, optionEquivLeft_X_none]

private lemma w305544 {y v : ι} (h : v ≠ y) :
    w453937 y (X v : MvPolynomial ι K) = Polynomial.C (w783912 y (X ⟨v, h⟩)) := by
  simp [w453937, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

private lemma w739091 (y : ι) (a : K) :
    w453937 y (C a : MvPolynomial ι K) = Polynomial.C (w169608 y a) := by
  simp [w453937, w169608, optionEquivLeft_C]

private def v452367 (y : ι) (ρ : w286863 y K) (v : ι) : w286863 y K :=
  if h : v = y then ρ else w783912 y (X ⟨v, h⟩)

private lemma w087124 (y : ι) (ρ : w286863 y K) (p : MvPolynomial ι K) :
    (w453937 y p).eval ρ = eval₂Hom (w169608 y) (v452367 y ρ) p := by
  have key : (Polynomial.evalRingHom ρ).comp (w453937 y) =
      eval₂Hom (w169608 y) (v452367 y ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w739091]
    · intro v
      by_cases h : v = y
      · subst h
        simp [w674820, v452367]
      · simp [w305544 h, v452367, h]
  exact RingHom.congr_fun key p

private lemma w311847 (y : ι) (p : MvPolynomial ι K) :
    Polynomial.derivative (w453937 y p) = w453937 y (pderiv y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [w739091]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, pderiv_X]
    by_cases h : v = y
    · subst h
      simp [w674820]
      ring
    · simp [w305544 h, Ne.symm h]
      ring

private lemma w616165 (y : ι) {p : MvPolynomial ι K} (hy : y ∉ p.vars)
    (hp : p ≠ 0) (ρ : w286863 y K) : (w453937 y p).eval ρ ≠ 0 := by
  have h0 : (w453937 y p).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((w567943 y p).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hy (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
  intro he
  rw [hc, Polynomial.eval_C] at he
  rw [he, map_zero, ← map_zero (w453937 (K := K) y)] at hc
  exact hp (w636126 y hc)

omit [DecidableEq ι] in
private lemma w953355 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {g₁ g₂ : ι → S} {p : MvPolynomial ι R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂Hom f g₁ p = eval₂Hom f g₂ p :=
  eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

omit [DecidableEq ι] in
private lemma w765992 {S : Type*} [CommRing S] {_ : Algebra ℤ S} (x : ι → S)
    (q : MvPolynomial ι ℤ) : aeval x q = eval₂Hom (Int.castRingHom S) x q := by
  rw [aeval_def, coe_eval₂Hom, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S)]

omit [DecidableEq ι] in
private lemma w082709 (y : ι) (x : ι → w286863 y K) (q : MvPolynomial ι ℤ) :
    eval₂Hom (w169608 y) x (map (Int.castRingHom K) q) =
      eval₂Hom (Int.castRingHom (w286863 y K)) x q := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
private lemma w075406 {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (v : ι) (p : MvPolynomial ι R) : (map f p).degreeOf v ≤ p.degreeOf v := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ degrees_map_le

theorem w163901 : w111533 := by
  intro ι _ V P K _ r hrv hrd hΔ w307406
  classical
  have w428092 : ∀ q : MvPolynomial ι ℤ, q ∣ V.Δ → map (Int.castRingHom K) q ≠ 0 := by
    intro q hq h0
    apply hΔ
    have := map_dvd (map (Int.castRingHom K)) hq
    rw [h0] at this
    exact zero_dvd_iff.mp this
  have w559697 : ∀ q : MvPolynomial ι ℤ, (∀ v ∈ q.vars, v ∉ V.dependent) →
      P.w719260 ∉ (map (Int.castRingHom K) q).vars :=
    fun q hq hy => hq _ (vars_map (p := q) (f := Int.castRingHom K) hy) P.w030057
  have hG := P.w108578
  set G := V.eqn ⟨P.w719260, P.w030057⟩ with w281082
  set g := w453937 P.w719260 (map (Int.castRingHom K) G) with w799495
  have hlead := w616165 P.w719260 (w559697 _ P.w035393)
    (w428092 _ P.w555777)
  have w169966 : (w453937 P.w719260 (map (Int.castRingHom K) P.leading)).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((w567943 _ _).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact w559697 _ P.w035393 (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hlc := Polynomial.eq_C_of_natDegree_eq_zero w169966
  have hc0 : (w453937 P.w719260 (map (Int.castRingHom K) P.leading)).coeff 0 ≠ 0 := by
    have h := hlead 0
    rwa [hlc, Polynomial.eval_C] at h
  have w192123 : g.natDegree = P.degree := by
    rw [w799495, hG, map_add, map_mul, map_pow, map_add, map_mul, map_pow, hlc, map_X,
      w674820, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow _ _ hc0
    · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc0]
      exact (w567943 _ _).trans_lt
        ((w075406 _ _ _).trans_lt P.w768566)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at w192123
    exact P.degree_pos.ne w192123
  have w585416 : ∀ ρ, g.IsRoot ρ → ¬ (Polynomial.derivative g).IsRoot ρ := by
    intro ρ hρ hd
    have hb := congrArg (fun q => (w453937 P.w719260 (map (Int.castRingHom K) q)).eval ρ)
      P.w096180
    simp only [map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul] at hb
    rw [← pderiv_map, ← w311847, ← w799495] at hb
    rw [Polynomial.IsRoot.def] at hρ hd
    rw [hρ, hd, mul_zero, mul_zero, add_zero] at hb
    exact w616165 P.w719260 (w559697 _ P.w066564)
      (w428092 _ P.w411171) ρ hb.symm
  have w622330 : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h0, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg0).1 (not_le.1 h)
    exact w585416 t h0 h1
  have hcard : g.roots.toFinset.card = P.degree := by
    rw [Multiset.toFinset_card_of_nodup w622330, IsAlgClosed.card_roots_eq_natDegree, w192123]
  have w836756 : ∀ ρ ∈ g.roots.toFinset, (w453937 P.w719260 r).eval ρ = 0 := by
    intro ρ hρ
    have w432456 : g.eval ρ = 0 := (Polynomial.mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)
    set pt := v452367 P.w719260 ρ with w167635
    set ev := eval₂Hom (Int.castRingHom (w286863 P.w719260 K)) with w000881
    let x : ι → w286863 P.w719260 K := fun v =>
      if v ∈ V.dependent ∧ v ≠ P.w719260 then ev pt (P.w374670 v) / ev pt P.denominator
      else pt v
    have w763468 : ∀ v, (v ∉ V.dependent ∨ v = P.w719260) → x v = pt v := by
      intro v w573381
      simp only [x]
      rw [ite_eq_right (by tauto)]
    have hden : ev pt P.denominator ≠ 0 := by
      rw [w000881, ← w082709, ← w087124]
      exact w616165 P.w719260 (w559697 _ P.w131410)
        (w428092 _ P.w856439) ρ
    have heq : ∀ i, eval₂Hom (Int.castRingHom (w286863 P.w719260 K)) x (V.eqn i) = 0 := by
      rintro ⟨i, hi⟩
      by_cases w265220 : i = P.w719260
      · have hsub : (⟨i, hi⟩ : V.dependent) = ⟨P.w719260, P.w030057⟩ := Subtype.ext w265220
        rw [hsub, w953355 _ (g₂ := pt)
          (fun v w573381 => w763468 v (P.w271371 v w573381)), ← w281082, ← w082709,
          ← w087124, ← w799495]
        exact w432456
      · rw [P.w534404 ⟨i, hi⟩ w265220, map_sub, map_mul, eval₂Hom_X',
          w953355 _ (g₂ := pt)
            (fun v w573381 => w763468 v (Or.inl (P.w131410 v w573381))),
          w953355 _ (g₂ := pt) (p := P.w374670 i)
            (fun v w573381 => w763468 v (P.w674642 i hi w265220 v w573381))]
        simp only [x, ite_eq_left (And.intro hi w265220)]
        rw [← w000881, mul_div_cancel₀ _ hden, sub_self]
    have hr := @w307406 (w286863 P.w719260 K) _ (w169608 P.w719260).toAlgebra x
      (fun i => by rw [w765992]; exact heq i)
    rw [w087124, ← w953355 _ (fun v w573381 => w763468 v (hrv v w573381))]
    exact hr
  have w579418 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (w453937 P.w719260 r)
    g.roots.toFinset w836756 (by rw [hcard]; exact (w567943 _ r).trans_lt hrd)
  exact w636126 P.w719260 (w579418.trans (map_zero _).symm)

end w439130.w611278
