module
public import P.M08095
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

namespace w729997

universe w

open MvPolynomial

section Factorisation

variable {A σ : Type*} [CommRing A] [Finite σ]

noncomputable def w174487 (σ : Type*) [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).toFinset

lemma w651605 {n : ℕ} {m : σ →₀ ℕ} :
    m ∈ w174487 σ n ↔ (m.sum fun _ e => e) ≤ n := by
  simp only [w174487, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

abbrev w916020 (σ : Type*) [Finite σ] (n : ℕ) : Type _ :=
  w174487 σ n ⊕ w174487 σ n

noncomputable def w947474 (A σ : Type*) [CommRing A] [Finite σ] (n : ℕ)
    (side : w174487 σ n → w916020 σ n) : MvPolynomial σ (MvPolynomial (w916020 σ n) A) :=
  ∑ m : w174487 σ n, monomial (m : σ →₀ ℕ) (X (side m))

open Classical in
lemma w200357 (n : ℕ) (side : w174487 σ n → w916020 σ n) (m : σ →₀ ℕ) :
    (w947474 A σ n side).coeff m = if h : m ∈ w174487 σ n then X (side ⟨m, h⟩) else 0 := by
  classical
  simp only [w947474, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      exact fun e => (hb (Subtype.ext e)).elim
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact (h b.2).elim

omit [Finite σ] in
lemma w955726 {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

lemma w081595 (n : ℕ) (side : w174487 σ n → w916020 σ n) :
    (w947474 A σ n side).totalDegree ≤ n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  exact (totalDegree_monomial_le _ _).trans (w651605.1 m.2)

noncomputable def w377334 (F : MvPolynomial σ A) (n : ℕ) :
    Ideal (MvPolynomial (w916020 σ n) A) :=
  Ideal.span (Set.range fun m =>
    (w947474 A σ n Sum.inl * w947474 A σ n Sum.inr - map C F).coeff m)

abbrev w909300 (F : MvPolynomial σ A) (n : ℕ) : Type _ :=
  MvPolynomial (w916020 σ n) A ⧸ w377334 F n

lemma w885966 {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A) (n : ℕ)
    (φ : w909300 F n →ₐ[A] K) :
    ∃ G H : MvPolynomial σ K, G * H = map (algebraMap A K) F ∧ G.totalDegree ≤ n ∧
      H.totalDegree ≤ n := by
  set ψ : MvPolynomial (w916020 σ n) A →+* K :=
    (φ.comp (Ideal.Quotient.mkₐ A (w377334 F n))).toRingHom
  refine ⟨map ψ (w947474 A σ n Sum.inl), map ψ (w947474 A σ n Sum.inr), ?_,
    (w955726 _ _).trans (w081595 _ _),
    (w955726 _ _).trans (w081595 _ _)⟩
  have w225531 : ψ.comp C = algebraMap A K := by
    ext a
    exact (φ.comp (Ideal.Quotient.mkₐ A (w377334 F n))).commutes a
  rw [← sub_eq_zero, ← map_mul, ← w225531, ← map_map, ← map_sub]
  ext m
  rw [coeff_map]
  have hm : (w947474 A σ n Sum.inl * w947474 A σ n Sum.inr - map C F).coeff m ∈
      w377334 F n := Ideal.subset_span ⟨m, rfl⟩
  change φ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
  simp

lemma w571749 {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A)
    (n : ℕ) (G H : MvPolynomial σ K) (hGH : G * H = map (algebraMap A K) F)
    (hG : G.totalDegree ≤ n) (hH : H.totalDegree ≤ n) :
    Nonempty (w909300 F n →ₐ[A] K) := by
  classical
  set ψ : MvPolynomial (w916020 σ n) A →ₐ[A] K :=
    aeval (Sum.elim (fun m => G.coeff (m : σ →₀ ℕ)) (fun m => H.coeff (m : σ →₀ ℕ)))
  have key : ∀ (P : MvPolynomial σ K) (side : w174487 σ n → w916020 σ n),
      P.totalDegree ≤ n → (∀ m, ψ (X (side m)) = P.coeff (m : σ →₀ ℕ)) →
      map ψ.toRingHom (w947474 A σ n side) = P := by
    intro P side hP w910240
    ext m
    rw [coeff_map, w200357]
    split_ifs with h
    · exact w910240 _
    · symm
      by_contra w713276
      exact h (w651605.2 ((le_totalDegree (mem_support_iff.2 w713276)).trans hP))
  have w132576 := key G Sum.inl hG fun m => by simp [ψ]
  have w907650 := key H Sum.inr hH fun m => by simp [ψ]
  have w225531 : ψ.toRingHom.comp C = algebraMap A K := by
    ext a
    simp
  refine ⟨Ideal.Quotient.liftₐ _ ψ fun x hx => ?_⟩
  have hle : w377334 F n ≤ RingHom.ker ψ.toRingHom := by
    refine (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).2 ?_
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, map_sub, map_mul, w132576, w907650, map_map,
      w225531, hGH, sub_self]
    simp
  exact hle hx

end Factorisation

lemma w184547 {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : IsUnit P) : P.totalDegree = 0 :=
  (isUnit_iff_totalDegree_of_isReduced.1 h).2

lemma w158064 {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : 0 < P.totalDegree) : ¬IsUnit P := fun hu => by
  rw [w184547 hu] at h
  exact h.false

lemma w141381 {K σ : Type*} [Field K] {P : MvPolynomial σ K} (h0 : P ≠ 0)
    (h : P.totalDegree = 0) : IsUnit P := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at h0 ⊢
  exact (Ne.isUnit fun hc => h0 (by rw [hc, C_0])).map C

lemma w190799 {A σ K : Type*} [CommRing A] [Field K] (f : A →+* K)
    (F : MvPolynomial σ A) (m : σ →₀ ℕ) (hm : (m.sum fun _ e => e) = F.totalDegree)
    (hc : f (F.coeff m) ≠ 0) : (map f F).totalDegree = F.totalDegree :=
  le_antisymm (w955726 f F)
    (hm ▸ le_totalDegree (mem_support_iff.2 (by rwa [coeff_map])))

theorem w888025 {A σ : Type*} (Ω : Type*) [CommRing A] [Finite σ] [Field Ω]
    [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] (F : MvPolynomial σ A)
    (hF : Irreducible (MvPolynomial.map (algebraMap A Ω) F)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      Irreducible (MvPolynomial.map (algebraMap A k) F) := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective A Ω
  set d := F.totalDegree with hd
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF.ne_zero (map_zero _)
  obtain ⟨m, w118301, hm⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF0)
    (fun s => s.sum fun _ e => e)
  have w424745 : (m.sum fun _ e => e) = d := hm.symm
  set c := F.coeff m
  have hc : c ≠ 0 := mem_support_iff.1 w118301
  have w911629 : algebraMap A Ω c ≠ 0 := fun h => hc (hinj (by rw [h, map_zero]))
  have w249252 : (map (algebraMap A Ω) F).totalDegree = d := w190799 _ F m w424745 w911629
  have w110546 : 0 < d := by
    rw [← w249252, Nat.pos_iff_ne_zero]
    exact fun h => hF.not_isUnit (w141381 hF.ne_zero h)
  have hempty : IsEmpty (w909300 F (d - 1) →ₐ[A] Ω) := by
    refine ⟨fun φ => ?_⟩
    obtain ⟨G, H, hGH, hG, hH⟩ := w885966 F (d - 1) φ
    have w736210 : G ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, zero_mul])
    have w152520 : H ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, mul_zero])
    have hsum := totalDegree_mul_of_isDomain w736210 w152520
    rw [hGH, w249252] at hsum
    rcases hF.isUnit_or_isUnit hGH.symm with hu | hu <;>
      · rw [w184547 hu] at hsum
        omega
  obtain ⟨a₁, ha₁, w823099⟩ := w729017 A
    (w909300 F (d - 1)) Ω hempty
  refine ⟨c * a₁, fun h => ?_, fun k _ _ hk => ?_⟩
  · have := congrArg (algebraMap A Ω) h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero w911629 (fun h' => ha₁ (hinj (by rw [h', map_zero]))) this
  rw [map_mul] at hk
  have w960916 : algebraMap A k c ≠ 0 := left_ne_zero_of_mul hk
  have w390366 : algebraMap A k a₁ ≠ 0 := right_ne_zero_of_mul hk
  have hdk : (map (algebraMap A k) F).totalDegree = d := w190799 _ F m w424745 w960916
  have hP0 : map (algebraMap A k) F ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdk
    omega
  refine ⟨w158064 (hdk ▸ w110546), fun G H hGH => ?_⟩
  by_contra w713276
  rw [not_or] at w713276
  have w736210 : G ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, zero_mul])
  have w152520 : H ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, mul_zero])
  have hsum := totalDegree_mul_of_isDomain w736210 w152520
  rw [← hGH, hdk] at hsum
  have w914767 : G.totalDegree ≠ 0 := fun h => w713276.1 (w141381 w736210 h)
  have w740734 : H.totalDegree ≠ 0 := fun h => w713276.2 (w141381 w152520 h)
  obtain ⟨φ⟩ := w571749 F (d - 1) G H hGH.symm (by omega) (by omega)
  apply w390366
  rw [← φ.commutes, w823099, map_zero]

end w729997
