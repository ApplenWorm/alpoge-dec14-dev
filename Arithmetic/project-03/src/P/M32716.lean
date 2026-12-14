module
public import P.M53790
public import P.M55241

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w121370 (d : ℕ) : w677134 d (0 : w951984 g) := by
  simpa using w016911 (g := g) (w583883 d)

private theorem w173053 : w677134 0 (1 : w951984 g) := by
  simpa using w016911 (g := g) (w817499 (g := g) 1)

private theorem w677134.w808297 {d : ℕ} (q : ℚ) {x : w951984 g}
    (hx : w677134 d x) : w677134 d (algebraMap ℚ (w951984 g) q * x) := by
  have hq : algebraMap ℚ (w951984 g) q = algebraMap (w034115 g) (w951984 g)
      (algebraMap ℂ (w034115 g) (algebraMap ℚ ℂ q)) :=
    congrArg (fun f : ℚ →+* w951984 g => f q) (RingHom.ext_rat _
      ((algebraMap (w034115 g) (w951984 g)).comp ((algebraMap ℂ (w034115 g)).comp (algebraMap ℚ ℂ))))
  have h := (w016911 (w817499 (g := g) (algebraMap ℚ ℂ q))).mul hx
  rwa [zero_add, ← hq] at h

private theorem w677134.w766921 {w : ℕ} {x : w951984 g} (hx : w677134 w x)
    (n : ℕ) : w677134 (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact w173053
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

private theorem w677134.w068511 {ι : Type*} (t : Finset ι) (deg : ι → ℕ)
    (x : ι → w951984 g) (hx : ∀ i ∈ t, w677134 (deg i) (x i)) :
    w677134 (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact w173053
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem w677134.w538971 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → w951984 g)
    (hx : ∀ i ∈ t, w677134 d (x i)) : w677134 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact w121370 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem w877634 {σ : Type*} {w : σ → ℕ} {x : σ → w951984 g}
    (hx : ∀ s, w677134 (w s) (x s)) {G : MvPolynomial σ ℚ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : w677134 d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine w677134.w538971 _ _ fun m hm => ?_
  refine w677134.w808297 _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact w677134.w068511 _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact w677134.w766921 (hx i) (m i)

private theorem w677134.w164596 {m d : ℕ} {a b : w951984 g}
    (ha : w677134 m a) (hb : w677134 d b) (w055743 : b ≠ 0) (hdm : d ≤ m) :
    w677134 (m - d) (a / b) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hae⟩ := ha
  obtain ⟨e₂, P', Q', hQ', hP', w519614, hbe⟩ := hb
  have hinj := IsFractionRing.injective (w034115 g) (w951984 g)
  have w928189 : P' ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hbe
    exact hbe.elim w055743 ((map_ne_zero_iff _ hinj).mpr hQ')
  refine ⟨e₁ + (d + e₂), P * Q', Q * P', mul_ne_zero hQ w928189, ?_, hQf.mul hP', ?_⟩
  · convert hP.mul w519614 using 1
    omega
  · rw [map_mul, map_mul, ← hae, ← hbe]
    field_simp

private theorem w154337
    (o : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) :
    w677134 (w794764 g M o) (w874278 g M o) := by
  rcases o with _ | a | f | E
  · exact w016911 (w817499 _)
  · exact w016911 (w246717 M a)
  · exact w016911 (w656840 M f)
  · exact w016911 (w808388 M E)

private theorem w514213 {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private theorem w415721 {P : MvPolynomial
    (Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) ℚ}
    (hP : P ∈ RingHom.ker (aeval (R := ℚ) (w874278 g M))) (m : ℕ) :
    weightedHomogeneousComponent (w794764 g M) m P ∈ RingHom.ker (aeval (R := ℚ) (w874278 g M)) := by
  classical
  rw [RingHom.mem_ker] at hP ⊢
  have hsum : ∑ k ∈ P.support.image (Finsupp.weight (w794764 g M)),
      aeval (w874278 g M) (weightedHomogeneousComponent (w794764 g M) k P) = 0 := by
    rw [← map_sum, w514213, hP]
  by_cases hm : m ∈ P.support.image (Finsupp.weight (w794764 g M))
  · exact w677134.v450144 (fun k _ => w877634
      w154337 (weightedHomogeneousComponent_isWeightedHomogeneous k P)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hm (Finset.mem_image.2 ⟨d, hd, hdm⟩),
      map_zero]

private theorem w388344 {σ : Type*} {w : σ → ℕ}
    (P : MvPolynomial σ ℚ) {H : MvPolynomial σ ℚ} {D k : ℕ} (hH : H.IsWeightedHomogeneous w D)
    (hk : k < D) : weightedHomogeneousComponent w k (P * H) = 0 := by
  classical
  ext μ
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hμ
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun w085426 hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : H.coeff w085426.2 = 0
    · rw [hb, mul_zero]
    · have h1 := hH hb
      have h2 : Finsupp.weight w μ = Finsupp.weight w w085426.1 + Finsupp.weight w w085426.2 := by
        rw [← hab, map_add]
      omega
  · rfl

private theorem w643696 {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] (w233979 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s H : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hH : H.IsWeightedHomogeneous w d) (w152520 : H ∉ 𝔭) (w424745 : m < d)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 s) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H))) :
    s ∈ 𝔭 := by
  classical
  obtain ⟨p, hp, hpe⟩ := hint
  have hinj := IsFractionRing.injective (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have w837062 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact w152520
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p)
    (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 s) /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H)) (Ideal.Quotient.mk 𝔭 H)
  rw [mul_div_cancel₀ _ w837062, hpe, mul_zero, Polynomial.eval₂_at_apply, map_eq_zero_iff _ hinj,
    Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
  choose Q hQ using fun i => Ideal.Quotient.mk_surjective (I := 𝔭) (p.coeff i)
  have hmem : ∑ i ∈ Finset.range p.natDegree, Q i * (H ^ (p.natDegree - i) * s ^ i) +
      s ^ p.natDegree ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, map_pow, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_scaleRoots, map_mul, map_mul, map_pow, map_pow, hQ, mul_assoc]
  have hsn : (s ^ p.natDegree).IsWeightedHomogeneous w (p.natDegree * m) := by
    simpa using hs.pow p.natDegree
  have hc := w233979 _ hmem (p.natDegree * m)
  rw [map_add, map_sum, Finset.sum_eq_zero fun i hi => ?_, zero_add,
    hsn.weightedHomogeneousComponent_same] at hc
  · exact ‹𝔭.IsPrime›.mem_of_pow_mem _ hc
  · rw [Finset.mem_range] at hi
    refine w388344 _ ((hH.pow _).mul (hs.pow _)) ?_
    have h3 : (p.natDegree - i) * m < (p.natDegree - i) * d :=
      Nat.mul_lt_mul_of_pos_left w424745 (Nat.sub_pos_of_lt hi)
    have h4 : p.natDegree * m = (p.natDegree - i) * m + i * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi.le]
    rw [smul_eq_mul, smul_eq_mul]
    omega

private theorem w890998 (P : MvPolynomial
    (Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) ℚ) :
    aeval (w874278 g M) P ∈ w868461 g M := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [aeval_C, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem hP hQ
  | mul_X P o hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (Subfield.subset_closure ⟨o, rfl⟩)

theorem w208355 {x : w951984 g} (hx : x ∈ w868461 g M)
    (hint : IsIntegral (w181654 g M) x) : ∃ (D : ℕ) (xs : ℕ → w951984 g),
    (∀ d, w677134 d (xs d) ∧ xs d ∈ w868461 g M ∧ IsIntegral (w181654 g M) (xs d)) ∧
      x = ∑ d ∈ Finset.range D, xs d := by
  classical
  set ev : MvPolynomial (Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) ℚ →ₐ[ℚ]
    w951984 g := aeval (w874278 g M) with w000881
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hκ : Function.Injective (Ideal.kerLiftAlg ev) := Ideal.kerLiftAlg_injective ev
  let ψ : FractionRing (MvPolynomial (Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) ℚ ⧸
      RingHom.ker ev) →+* w951984 g := IsFractionRing.lift hκ
  have hψ : ∀ a, ψ (algebraMap _ _ a) = (Ideal.kerLiftAlg ev) a := IsFractionRing.lift_algebraMap hκ
  have w509672 : ∀ P, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) P)) = ev P := fun P =>
    (hψ _).trans (Ideal.kerLiftAlg_mk ev P)
  have hA : ∀ P, ev P ∈ w181654 g M := fun P => by
    rw [w181654, Algebra.adjoin_range_eq_range_aeval, w000881]
    exact ⟨P, rfl⟩
  have w332812 : ∀ a, (Ideal.kerLiftAlg ev) a ∈ w181654 g M := fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.kerLiftAlg_mk ev]
    exact hA P
  let e₀ := (Ideal.kerLiftAlg ev).codRestrict (w181654 g M) w332812
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun a => ?_⟩
    have ha : (a : w951984 g) ∈ ev.range := by
      rw [w000881, ← Algebra.adjoin_range_eq_range_aeval]
      exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨Ideal.Quotient.mk _ P, Subtype.ext hP⟩
  let e := RingEquiv.ofBijective e₀ he₀
  have he : ∀ a, ((e a : w181654 g M) : w951984 g) = (Ideal.kerLiftAlg ev) a := fun _ => rfl
  have hrange : w868461 g M ≤ ψ.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    exact ⟨_, (w509672 (X o)).trans (aeval_X _ o)⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (hrange hx)
  have hcomp : (algebraMap (w181654 g M) (w951984 g)).comp e.toRingHom =
      ψ.comp (algebraMap _ _) := RingHom.ext fun a => (he a).trans (hψ a).symm
  have hy : IsIntegral (MvPolynomial (Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) ℚ ⧸
      RingHom.ker ev) y := by
    obtain ⟨p, hp, hpe⟩ := hint
    refine ⟨p.map (e.symm : w181654 g M →+* _), hp.map _, ψ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert hpe using 2
    ext a
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hψ]
    rw [← he, e.apply_symm_apply]
    rfl
  obtain ⟨H, d, hH, w152520, T, s, hs, w754174, w159931⟩ :=
    w439130.w611278.v276569.w084640 w439130.w611278.v276569.w792209
      w439130.w611278.v276569.w439102 _ (w794764 g M) (RingHom.ker ev)
      (fun P hP m => w415721 hP m) y hy
  have w802918 : ev H ≠ 0 := fun h0 => w152520 (RingHom.mem_ker.mpr h0)
  have w426464 : ∀ m, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) (s m)) /
      algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) H)) = ev (s m) / ev H := fun m => by
    rw [map_div₀, w509672, w509672]
  have w548380 : ∀ m ∈ T, IsIntegral (w181654 g M) (ev (s m) / ev H) := fun m hm => by
    rw [← w426464]
    exact (w159931 m hm).map_of_comp_eq _ ψ hcomp
  have w513444 : ∀ m ∈ T, m < d → ev (s m) / ev H = 0 := fun m hm w424745 => by
    rw [RingHom.mem_ker.mp (w643696
      (fun P hP k => w415721 hP k) (hs m) hH w152520 w424745 (w159931 m hm)),
      zero_div]
  have w591794 : ∀ m, d ≤ m → w677134 (m - d) (ev (s m) / ev H) := fun m hdm =>
    w677134.w164596 (w877634 w154337 (hs m))
      (w877634 w154337 hH) w802918 hdm
  have w637631 : ∀ m, ev (s m) / ev H ∈ w868461 g M := fun m =>
    div_mem (w890998 _) (w890998 _)
  refine ⟨T.sup id + 1, fun k => if k + d ∈ T then ev (s (k + d)) / ev H else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with hk
    · refine ⟨?_, w637631 _, w548380 _ hk⟩
      simpa using w591794 (k + d) (Nat.le_add_left d k)
    · exact ⟨w121370 k, zero_mem _, isIntegral_zero⟩
  · rw [w754174, map_sum, Finset.sum_congr rfl fun m _ => w426464 m]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k + d) (fun k _ hk => ?_) (fun a _ _ b _ _ hab => by omega)
      (fun m hm hm0 => ?_) (fun k _ hk => ?_)
    · by_contra w602379
      exact hk (ite_eq_right w602379)
    · have hdm : d ≤ m := by
        by_contra hlt
        exact hm0 (w513444 m hm (by omega))
      refine ⟨m - d, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le m d).trans
        (Finset.le_sup (f := id) hm))), ?_, by omega⟩
      rwa [Nat.sub_add_cancel hdm, ite_eq_left hm]
    · have w602379 : k + d ∈ T := by
        by_contra w602379
        exact hk (ite_eq_right w602379)
      exact ite_eq_left w602379

end w439130.w611278.w808686
