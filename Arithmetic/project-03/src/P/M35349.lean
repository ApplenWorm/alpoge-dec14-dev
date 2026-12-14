module
public import P.M29338

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

variable {k : Type} [Field k]

private theorem w597758 {σ R S : Type} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Injective φ) (Q : MvPolynomial σ R) :
    (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective Q hφ]

private theorem w271439 {σ R : Type} [CommRing R] [Nontrivial R] [Fintype σ]
    (a : R) (b : σ → R) : (C a + ∑ s, X s * C (b s) : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun s _ => ?_))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_X s).le

private theorem w166813 {σ R : Type} [Finite σ] [CommRing R] [Algebra k R]
    (φ : R →+* R) (s : k) (Q : MvPolynomial σ R) (I : σ →₀ ℕ) :
    (eval₂ (C.comp φ) (fun i => s • X i) Q).coeff I = s ^ I.degree • φ (Q.coeff I) := by
  classical
  have := Fintype.ofFinite σ
  induction Q using MvPolynomial.induction_on' with
  | monomial J a =>
    have hX (i : σ) (e : ℕ) :
        (s • X i : MvPolynomial σ R) ^ e = C (algebraMap k R s) ^ e * X i ^ e := by
      rw [← algebraMap_smul R s (X i : MvPolynomial σ R), smul_eq_C_mul, mul_pow]
    have w513829 : (J.prod fun i e => (s • X i : MvPolynomial σ R) ^ e) =
        monomial J (algebraMap k R (s ^ J.degree)) := by
      simp only [hX, Finsupp.prod_mul, monomial_eq, map_pow]
      congr 1
      rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    rw [eval₂_monomial, w513829, RingHom.comp_apply, C_mul_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h, Algebra.smul_def, mul_comm]
    · rw [map_zero, smul_zero]
  | add Q Q' hQ hQ' =>
    simp only [eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hQ, hQ', map_add,
      smul_add]

private theorem w931622 [Infinite k] : (Set.univ : Set kˣ).Infinite := by
  refine Set.Infinite.of_image Units.val ?_
  have : Units.val '' (Set.univ : Set kˣ) = {0}ᶜ := by
    ext x
    simp only [Set.image_univ, Set.mem_range, Set.mem_compl_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
  rw [this, Set.compl_eq_univ_sdiff]
  exact Set.infinite_univ.sdiff (Set.finite_singleton 0)

private theorem v420879.w182354 {𝒮 : w192698 k} (𝒜 : v420879 𝒮) (a : 𝒮.Red) :
    (𝒜.w049599 1).w621966 a = a := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝒮.grade a]
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒮.grade a, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(𝒜.w049599 1).w375310 d _ (SetLike.coe_mem _), Units.val_one, one_pow, one_smul]

private theorem w242866 (w557112 : w545823) {p : ℕ} {𝒮 : w192698 k}
    {𝒜 : v420879 𝒮} {P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red}
    (hP : 𝒜.w116216 p P) (l : 𝒮.v493898) (f : 𝒮.Frame) : (P l f).totalDegree ≤ 𝒮.dim := by
  obtain ⟨-, w287526, ϖ, -, -, w724196⟩ := hP.1
  rw [← w597758 (φ := (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) 𝒜.w927926,
    show map _ (P l f) = _ from w724196 l f, w194980.w428298.polynomial, w194980.w428298.w774583]
  refine w557112 _ _ _ _ _ (fun i a => ?_) fun i b => ?_
  · simp only [Matrix.of_apply, Sum.elim_inl, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, w194980.w428298.v157218]
    exact w271439 _ _
  · simp [w194980.w428298.v157218]

private theorem w821449 (w264867 : w940438) (w269974 : w433109)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Infinite k] {𝒮 : w192698 k} {𝒜 : v420879 𝒮}
    {P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hP : 𝒜.w116216 p P)
    (l : 𝒮.v493898) (f : 𝒮.Frame) (I : 𝒮.Coord →₀ ℕ) : (P l f).coeff I = 0 ∨
      ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.v668546 p ∧ (P l f).coeff I ∈ 𝒮.grade d := by
  refine (w264867 k 𝒮.Red 𝒮.grade Set.univ ((P l f).coeff I) (𝒮.v668546 p - p * I.degree)
    w931622 fun t _ => ⟨(𝒜.w049599 t).w621966, (𝒜.w049599 t).w375310, ?_⟩).imp_right
    fun ⟨d, hd, hmem⟩ => ⟨d, by omega, hmem⟩
  have h := congrArg (fun Q => Q.coeff I) (w269974 p k 𝒮 𝒜 P hP t 0 l f)
  simp only [zero_smul, map_zero, add_zero, coeff_smul, w166813] at h
  have ht : (t : k) ^ (p * I.degree) ≠ 0 := pow_ne_zero _ t.ne_zero
  rw [← Nat.cast_mul, zpow_sub₀ t.ne_zero, zpow_natCast, div_eq_inv_mul, mul_smul, ← h,
    smul_smul, ← pow_mul, inv_mul_cancel₀ ht, one_smul]
  rfl

private theorem v414582 (w208364 : w978262) (w269974 : w433109) {p : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k] {𝒮 : w192698 k} {𝒜 : v420879 𝒮}
    {P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hP : 𝒜.w116216 p P)
    (l : 𝒮.v493898) (f : 𝒮.Frame) (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A)
    (z : A) : eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) =
      eval₂ x t (P l f) := by
  have hC : (C.comp ((𝒜.w049599 1).w621966 : 𝒮.Red →+* 𝒮.Red) :
      𝒮.Red →+* MvPolynomial 𝒮.Coord 𝒮.Red) = C :=
    RingHom.ext fun a => by simp [𝒜.w182354 a]
  have hinv (w : k) : aeval (fun i => X i + C (w • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) = P l f := by
    have h := w269974 p k 𝒮 𝒜 P hP 1 w l f
    simp only [hC, Units.val_one, one_pow, one_smul, one_zpow] at h
    rwa [aeval_def, algebraMap_eq]
  simpa only [map_pow] using w208364 k 𝒮.Red 𝒮.Coord (P l f) _ hinv A x t z

theorem w871203 : w124981 := by
  intro w557112 w264867 w208364 w269974 p _ k _ _ _ 𝒮 𝒜 P hP l f
  exact ⟨w242866 w557112 hP l f, w821449 w264867 w269974 hP l f,
    v414582 w208364 w269974 hP l f⟩

end w439130.w611278.v160468
