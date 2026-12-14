module
public import P.M84204
public import P.M84338
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual.w195734

open MvPolynomial

section w768123

variable {ι R : Type} [CommRing R]

def w650267 (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ d ∈ Finset.range (N + 1), X i₀ ^ (N - d) * homogeneousComponent d P

theorem w344919 (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    (w650267 i₀ N P).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro d hd
  have hd' : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h := (isHomogeneous_X_pow i₀ (N - d)).mul (homogeneousComponent_isHomogeneous d P)
  rwa [Nat.sub_add_cancel hd'] at h

theorem w197166 {S : Type} [CommRing S] [Algebra R S] (i₀ : ι) {N : ℕ} {P : MvPolynomial ι R}
    (hN : P.totalDegree ≤ N) (v : ι → S) (w573381 : v i₀ = 1) : aeval v (w650267 i₀ N P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp only [w650267, map_sum, map_mul, map_pow, aeval_X, w573381, one_pow, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hN), Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
  intro d hd
  rw [homogeneousComponent_eq_zero d P (by simp at hd; omega), map_zero]

theorem w423357 {R' : Type} [CommRing R'] (f : R →+* R') (d : ℕ) (P : MvPolynomial ι R) :
    map f (homogeneousComponent d P) = homogeneousComponent d (map f P) := by
  ext m
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem w649532 {R' : Type} [CommRing R'] (f : R →+* R') (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    map f (w650267 i₀ N P) = w650267 i₀ N (map f P) := by
  simp only [w650267, map_sum, map_mul, map_pow, map_X, w423357]

end w768123

section Cone

variable {ι : Type}

theorem w322124 {L E : Type} [CommRing L] [CommRing E] (f : L →+* E) (v : ι → E) (P : MvPolynomial ι L)
    (d : ℕ) : (eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P).coeff d =
      eval₂ f v (homogeneousComponent d P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    have hP : homogeneousComponent d (monomial m r) = if m.degree = d then monomial m r else 0 := by
      ext n
      rw [coeff_homogeneousComponent, coeff_monomial]
      by_cases hmn : m = n
      · subst hmn
        by_cases h : m.degree = d <;> simp [h, coeff_monomial]
      · by_cases h : m.degree = d <;> simp [h, hmn, coeff_monomial]
    have w795580 : m.degree = ∑ i ∈ m.support, m i := rfl
    have w728137 : (m.prod fun c e => (Polynomial.X * Polynomial.C (v c)) ^ e) =
        Polynomial.C (m.prod fun c e => v c ^ e) * Polynomial.X ^ m.degree := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow,
        ← map_prod, w795580]
      ring
    rw [hP, eval₂_monomial, w728137, RingHom.comp_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : m.degree = d
    · rw [if_pos h.symm, if_pos h, eval₂_monomial]
    · rw [if_neg (Ne.symm h), if_neg h, eval₂_zero]
  | add p q hp hq => simp only [eval₂_add, Polynomial.coeff_add, hp, hq, map_add]

theorem w144454 {L E : Type} [Field L] [Field E] (f : L →+* E) (v : ι → E)
    (I : Ideal (MvPolynomial ι L)) (hhom : ∀ P ∈ I, ∀ d, homogeneousComponent d P ∈ I)
    (hrel : ∀ P d, P.IsHomogeneous d → (eval₂ f v P = 0 ↔ P ∈ I)) (P : MvPolynomial ι L) :
    eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P = 0 ↔
      P ∈ I := by
  classical
  set Q := eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P with hQ
  have w428092 : eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P =
      algebraMap (Polynomial E) (RatFunc E) Q := by
    rw [hQ, eval₂_comp_left]
    congr 1
    funext c
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    exact mul_comm _ _
  rw [w428092, map_eq_zero_iff _ (RatFunc.algebraMap_injective E)]
  constructor
  · intro h0
    rw [← sum_homogeneousComponent P]
    refine Ideal.sum_mem _ fun d _ => (hrel _ d (homogeneousComponent_isHomogeneous d P)).1 ?_
    rw [← w322124, ← hQ, h0, Polynomial.coeff_zero]
  · intro hP
    ext d
    rw [Polynomial.coeff_zero, hQ, w322124]
    exact (hrel _ d (homogeneousComponent_isHomogeneous d P)).2 (hhom P hP d)

end Cone

section Constants

variable {ι : Type}

theorem w259048 (L : IntermediateField ℚ w687479) (c : w687479)
    (h : ∀ σ : w687479 ≃ₐ[ℚ] w687479, (∀ l ∈ L, σ l = l) → σ c = c) : c ∈ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact h σ fun l hl => by simpa using (mem_fixingSubgroup_iff _).1 hσ l hl

theorem w563119 (L : IntermediateField ℚ w687479) (G : Set (MvPolynomial ι w687479)) (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L)
    (σ : w687479 →+* w687479) (hσ : ∀ l ∈ L, σ l = l) : ∀ P ∈ Ideal.span G, map σ P ∈ Ideal.span G := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    have h : map σ P = P := by
      ext m
      rw [coeff_map, hσ _ (hG P hP m)]
    rw [h]
    exact Ideal.subset_span hP
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul a P _ hP => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hP

theorem w711571 {E : Type} [Field E] [Algebra w687479 E] (L : IntermediateField ℚ w687479) (x : ι → E) (i₀ : ι)
    (hx₀ : x i₀ = 1) (I : Ideal (MvPolynomial ι w687479)) (hI : ∀ P d, P.IsHomogeneous d → (aeval x P = 0 ↔ P ∈ I))
    (hstab : ∀ σ : w687479 →+* w687479, (∀ l ∈ L, σ l = l) → ∀ P ∈ I, map σ P ∈ I) (r s : MvPolynomial ι L) (c : w687479)
    (hs : aeval x (map (algebraMap L w687479) s) ≠ 0)
    (h : aeval x (map (algebraMap L w687479) r) = algebraMap w687479 E c * aeval x (map (algebraMap L w687479) s)) :
    c ∈ L := by
  classical
  set a := algebraMap L w687479
  set P : MvPolynomial ι w687479 := map a r - C c * map a s with w799076
  have hP0 : aeval x P = 0 := by simp [w799076, h, aeval_C]
  set N := P.totalDegree
  have hH : w650267 i₀ N P ∈ I :=
    (hI _ N (w344919 i₀ N P)).1 (by rw [w197166 i₀ le_rfl x hx₀, hP0])
  apply w259048 L c
  intro σ hσ
  have hσ' : ∀ l ∈ L, (σ : w687479 →+* w687479) l = l := hσ
  have w481261 := hstab _ hσ' _ hH
  rw [w649532] at w481261
  have w795580 : (map (σ : w687479 →+* w687479) P).totalDegree ≤ N :=
    totalDegree_le_of_support_subset (support_map_subset _ _)
  have h0 := (hI _ N (w344919 i₀ N _)).2 w481261
  rw [w197166 i₀ w795580 x hx₀] at h0
  have w634888 : (σ : w687479 →+* w687479).comp a = a := by
    ext l
    exact hσ l l.2
  have w497904 : map (σ : w687479 →+* w687479) P = map a r - C (σ c) * map a s := by
    simp only [w799076, map_sub, map_mul, map_C, map_map, w634888]
    rfl
  rw [w497904] at h0
  simp only [map_sub, map_mul, aeval_C] at h0
  rw [h] at h0
  have h1 : (algebraMap w687479 E c - algebraMap w687479 E (σ c)) * aeval x (map a s) = 0 := by
    rw [← h0]
    ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ((algebraMap w687479 E).injective (sub_eq_zero.1 h2)).symm
  · exact absurd h2 hs

end Constants

section Field

def w085815 {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) : K →+* E where
  toFun k := (hK k).choose
  map_one' := e.injective (by rw [(hK 1).choose_spec, map_one]; rfl)
  map_mul' k l := e.injective (by rw [map_mul, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)
  map_zero' := e.injective (by rw [(hK 0).choose_spec, map_zero]; rfl)
  map_add' k l := e.injective (by rw [map_add, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)

theorem w092276 {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) (k : K) : e (w085815 e K hK k) = k :=
  (hK k).choose_spec

end Field

section Relations

variable [Algebra w687479 ℂ] {g M : ℕ}

theorem w266576 (τ : Matrix (Fin g) (Fin g) ℂ) {L : Type} [Field L] (a : L →+* w687479)
    (P : MvPolynomial (w935068 g M) L) :
    P ∈ w798904 L ((algebraMap w687479 ℂ).comp a) τ M ↔
      map a P ∈ w798904 w687479 (algebraMap w687479 ℂ) τ M := by
  simp only [w798904, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_assoc]

theorem w109704 (τ : Matrix (Fin g) (Fin g) ℂ) (L : IntermediateField ℚ w687479)
    (G : Set (MvPolynomial (w935068 g M) w687479))
    (hgen : Ideal.span G = w798904 w687479 (algebraMap w687479 ℂ) τ M)
    (hC : w798904 ℂ (RingHom.id ℂ) τ M ≤
      Ideal.map (map (algebraMap w687479 ℂ)) (w798904 w687479 (algebraMap w687479 ℂ) τ M))
    (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L) :
    w211016 L ((algebraMap w687479 ℂ).comp (algebraMap L w687479)) τ M := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [w798904, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  · refine hC.trans ?_
    rw [← hgen, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨P, hP, rfl⟩
    have w639332 : (P.coeffs : Set w687479) ⊆ Set.range (algebraMap L w687479) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hG P hP m⟩, rfl⟩
    obtain ⟨P', rfl⟩ := mem_range_map_iff_coeffs_subset.2 w639332
    rw [map_map]
    apply Ideal.mem_map_of_mem
    rw [w266576, ← hgen]
    exact Ideal.subset_span hP

end Relations

theorem w144763 (hgen : w798166) : w753675 := by
  intro w557215 w682047 _ g M hM τ hEven hτ E _ _ x hx hg S
  classical
  obtain ⟨w713276, -, -, w692779, -, hdiff⟩ := w557215 g M hM τ hEven hτ
  have w761935 := hgen g M τ hg hM hτ w713276 w692779 fun c => (hdiff c).1
  obtain ⟨G, hG⟩ : (w798904 w687479 (algebraMap w687479 ℂ) τ M).FG := IsNoetherian.noetherian _
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : w935068 g M → w687479, w046480 (algebraMap w687479 ℂ) (w667951 M τ) y₀ := by
    obtain ⟨y₀, hy₀⟩ := hτ.2 M 0 hM
    have hper : w443008 τ 0 = 0 := by
      funext j
      simp [w443008, Matrix.mulVec, dotProduct]
    rw [hper] at hy₀
    exact ⟨y₀, hy₀⟩
  obtain ⟨κ, hκ⟩ := hy₀
  obtain ⟨w183258, w856923⟩ : ∃ ζ : w687479, IsPrimitiveRoot ζ (M ^ 2) := by
    haveI : NeZero ((M ^ 2 : ℕ) : w687479) := ⟨by exact_mod_cast (pow_pos hM 2).ne'⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (M ^ 2) w687479)
      (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 (pow_pos hM 2)).ne')
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hζ⟩
  have hrep : ∀ e : E, ∃ r t : MvPolynomial (w935068 g M) w687479, e = aeval x r / aeval x t := fun e =>
    (IntermediateField.mem_adjoin_range_iff (F := w687479) x e).1 (hx.1 ▸ IntermediateField.mem_top)
  choose num den hnd using hrep
  let T : Finset w687479 := G.biUnion coeffs ∪ Finset.univ.image y₀ ∪ {w183258} ∪
    S.biUnion fun e => (num e).coeffs ∪ (den e).coeffs
  let L : IntermediateField ℚ w687479 := IntermediateField.adjoin ℚ (T : Set w687479)
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  haveI : NumberField L := {}
  have hT : ∀ c ∈ T, c ∈ L := fun c hc => IntermediateField.subset_adjoin ℚ _ hc
  have w543999 : ∀ P : MvPolynomial (w935068 g M) w687479, (∀ c ∈ P.coeffs, c ∈ T) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases h0 : P.coeff m = 0
    · rw [h0]
      exact zero_mem _
    · exact hT _ (hP _ (coeff_mem_coeffs m h0))
  have hlift : ∀ P : MvPolynomial (w935068 g M) w687479, (∀ m, P.coeff m ∈ L) →
      ∃ P' : MvPolynomial (w935068 g M) L, map (algebraMap L w687479) P' = P := by
    intro P hP
    have w639332 : (P.coeffs : Set w687479) ⊆ Set.range (algebraMap L w687479) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    exact mem_range_map_iff_coeffs_subset.2 w639332
  have w932139 : ∀ P ∈ (G : Set (MvPolynomial (w935068 g M) w687479)), ∀ m, P.coeff m ∈ L := fun P hP =>
    w543999 P fun c hc => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨P, hP, hc⟩)))
  letI w441548 : Algebra L (RatFunc E) :=
    ((algebraMap E (RatFunc E)).comp ((algebraMap w687479 E).comp (algebraMap L w687479))).toAlgebra
  let ρ : MvPolynomial (w935068 g M) L →ₐ[L] RatFunc E :=
    aeval fun c => RatFunc.X * algebraMap E (RatFunc E) (x c)
  have hcone : w099430 L ((algebraMap w687479 ℂ).comp (algebraMap L w687479)) τ M (RatFunc E) ρ := by
    ext P
    rw [RingHom.mem_ker]
    refine w144454 ((algebraMap w687479 E).comp (algebraMap L w687479)) x _ ?_ ?_ P
    · intro P hP d
      exact w081959 g M hg L _ τ hτ.1 P hP d
    · intro P d w513159
      rw [w266576, ← hx.2.2 _ d (w513159.map _), aeval_def, eval₂_map]
  have w502249 : ∀ c, ρ (X c) / ρ (X (w450659 hM)) = algebraMap E (RatFunc E) (x c) := by
    intro c
    simp only [ρ, aeval_X, hx.2.1, map_one, mul_one]
    exact mul_div_cancel_left₀ _ RatFunc.X_ne_zero
  have hi : (fun c => ρ (X c) / ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M))) =
      fun c => algebraMap E (RatFunc E) (x c) := funext w502249
  have w298820 : ∀ k ∈ w508860 hM ρ, ∃ r t : MvPolynomial (w935068 g M) L,
      k = algebraMap E (RatFunc E) (eval₂ ((algebraMap w687479 E).comp (algebraMap L w687479)) x r) /
        algebraMap E (RatFunc E) (eval₂ ((algebraMap w687479 E).comp (algebraMap L w687479)) x t) := by
    intro k hk
    rw [w508860, hi] at hk
    obtain ⟨r, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff (F := L) _ k).1 hk
    refine ⟨r, t, ?_⟩
    rw [aeval_def, aeval_def, eval₂_comp_left, eval₂_comp_left]
    rfl
  have hK : ∀ k : w508860 hM ρ, ∃ b, algebraMap E (RatFunc E) b = k := by
    rintro ⟨k, hk⟩
    obtain ⟨r, t, rfl⟩ := w298820 k hk
    exact ⟨_, map_div₀ _ _ _⟩
  let ψ : w508860 hM ρ →+* E := w085815 (algebraMap E (RatFunc E)) _ hK
  have hψ : ∀ k, algebraMap E (RatFunc E) (ψ k) = k := w092276 _ _ hK
  have w226897 : ψ.comp (algebraMap L (w508860 hM ρ)) = (algebraMap w687479 E).comp (algebraMap L w687479) := by
    ext l
    apply (algebraMap E (RatFunc E)).injective
    rw [RingHom.comp_apply, hψ]
    rfl
  have w183767 : ∀ c, ψ (w944897 hM ρ c) = x c := by
    intro c
    apply (algebraMap E (RatFunc E)).injective
    rw [hψ]
    exact w502249 c
  have w747953 : ∀ P : MvPolynomial (w935068 g M) L,
      ψ (aeval (w944897 hM ρ) P) = eval₂ ((algebraMap w687479 E).comp (algebraMap L w687479)) x P := by
    intro P
    rw [aeval_def, eval₂_comp_left, w226897]
    congr 1
    funext c
    exact w183767 c
  have w016587 : w475692 (algebraMap L w687479) ψ := by
    refine w682047 L (w508860 hM ρ) E (algebraMap L w687479) ψ ?_ w226897 ?_
    · intro k hk
      have hint : IsIntegral w687479 (ψ k) := by
        obtain ⟨p, w527694, hp⟩ := hk
        refine ⟨p.map (algebraMap L w687479), w527694.map _, ?_⟩
        rw [Polynomial.eval₂_map, ← w226897, ← Polynomial.hom_eval₂, hp, map_zero]
      obtain ⟨c, hc⟩ : ψ k ∈ (algebraMap w687479 E).range :=
        minpoly.mem_range_of_degree_eq_one (A := w687479) (x := ψ k)
          (IsAlgClosed.degree_eq_one_of_irreducible w687479 (minpoly.irreducible hint))
      obtain ⟨r, t, w098450⟩ := w298820 k k.2
      have w362415 : ψ k = eval₂ ((algebraMap w687479 E).comp (algebraMap L w687479)) x r /
          eval₂ ((algebraMap w687479 E).comp (algebraMap L w687479)) x t := by
        apply (algebraMap E (RatFunc E)).injective
        rw [hψ, map_div₀]
        exact w098450
      by_cases ht : eval₂ ((algebraMap w687479 E).comp (algebraMap L w687479)) x t = 0
      · rw [ht, div_zero] at w362415
        exact ⟨0, ψ.injective (by rw [w362415, map_zero, map_zero])⟩
      · have w916902 : c ∈ L := by
          refine w711571 L x (w450659 hM) hx.2.1 _ (fun P d hP => hx.2.2 P d hP) ?_ r t c ?_ ?_
          · intro σ hσ P hP
            rw [← hG] at hP ⊢
            exact w563119 L _ w932139 σ hσ P hP
          · rwa [aeval_def, eval₂_map]
          · rw [aeval_def, eval₂_map, aeval_def, eval₂_map]
            exact ((eq_div_iff ht).1 (hc.trans w362415)).symm
        refine ⟨⟨c, w916902⟩, ψ.injective ?_⟩
        rw [← RingHom.comp_apply ψ, w226897]
        exact hc
    · rw [eq_top_iff, ← hx.1]
      apply IntermediateField.adjoin_le_iff.2
      rintro _ ⟨c, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨w944897 hM ρ c, w183767 c⟩
  have hS : (S : Set E) ⊆ Set.range ψ := by
    intro e he
    have hmem : ∀ c ∈ (num e).coeffs ∪ (den e).coeffs, c ∈ T := fun c hc =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, hc⟩)
    obtain ⟨r, hr⟩ := hlift _ (w543999 _ fun c hc => hmem c (Finset.mem_union_left _ hc))
    obtain ⟨t, ht⟩ := hlift _ (w543999 _ fun c hc => hmem c (Finset.mem_union_right _ hc))
    refine ⟨aeval (w944897 hM ρ) r / aeval (w944897 hM ρ) t, ?_⟩
    rw [map_div₀, w747953, w747953]
    conv_rhs => rw [hnd e, ← hr, ← ht, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have w901455 : w183258 ∈ L := hT _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hyL : ∀ c, y₀ c ∈ L := fun c =>
    hT _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ c)))))
  refine ⟨L, inferInstance, inferInstance, algebraMap L w687479, fun c => ⟨y₀ c, hyL c⟩, RatFunc E, inferInstance,
    w441548, ρ, ψ, ⟨κ, hκ⟩, ⟨⟨w183258, w901455⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L w687479) w856923
      (algebraMap L w687479).injective⟩,
    w109704 τ L _ hG w761935 w932139, hcone, w016587, hS, w183767⟩

end w439130.w611278.Dual.w195734

namespace w439130.w611278.Dual

public theorem w246549 : w753675 :=
  w195734.w144763 w195734.w446738

end w439130.w611278.Dual
