module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open NumberField MvPolynomial w596018

variable {k : Type} [Field k] [NumberField k]

private theorem w957085 (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) :
    ∃ N : ℕ, 0 < N ∧ ∀ c : 𝓞 k, (N : k) * c ∈ Algebra.adjoin ℤ {(θ : k)} := by
  let pb : PowerBasis ℚ k :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : k))).map
      ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have hgen : pb.gen = θ := by simp [pb]
  have hint : IsIntegral ℤ pb.gen := hgen ▸ RingOfIntegers.isIntegral_coe θ
  have w175572 : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ fun i => by rw [PowerBasis.coe_basis]; exact hint.pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 w175572
  have hn' : (n : ℚ) = Algebra.discr ℚ pb.basis := by simpa using hn
  have w713276 : (n : ℚ) ≠ 0 := hn' ▸ Algebra.discr_not_zero_of_basis ℚ pb.basis
  refine ⟨n.natAbs, Int.natAbs_pos.2 (by exact_mod_cast w713276), fun c => ?_⟩
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint
    (RingOfIntegers.isIntegral_coe c)
  rw [← hn', hgen, Algebra.smul_def, map_intCast] at h
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice n with h2 | h2
  · rwa [h2]
  · rw [h2, Int.cast_neg, neg_mul]
    exact neg_mem h

omit [NumberField k] in
private theorem w141288 (θ : 𝓞 k) {z : k}
    (hz : z ∈ Algebra.adjoin ℤ {(θ : k)}) :
    ∃ n : Fin ((minpoly ℤ (θ : k)).natDegree + 1) → ℤ,
      z = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have w295639 : (minpoly ℤ (θ : k)).Monic := minpoly.monic (RingOfIntegers.isIntegral_coe θ)
  refine ⟨fun l => (p %ₘ minpoly ℤ (θ : k)).coeff l, ?_⟩
  have hlt : (p %ₘ minpoly ℤ (θ : k)).natDegree < (minpoly ℤ (θ : k)).natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le p w295639)
  change Polynomial.aeval (θ : k) p = _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ (θ : k)),
    Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  simp [zsmul_eq_mul]

private theorem w983262 (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) :
    ∃ N L : ℕ, 0 < N ∧ ∀ c : 𝓞 k, ∃ n : Fin (L + 1) → ℤ,
      (N : k) * c = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  obtain ⟨N, hN, hmem⟩ := w957085 θ hθ
  exact ⟨N, _, hN, fun c => w141288 θ (hmem c)⟩

private theorem w709611 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {G : MvPolynomial σ R} {e : ℕ} (hG : G.IsHomogeneous e) (c : S)
    (z : σ → S) : eval₂ f (fun i => c * z i) G = c ^ e * eval₂ f z G := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hd]
  ring

private def w477221 (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i, by have := i.isLt; omega⟩

private def w513637 (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i + 1, by have := i.isLt; omega⟩

private theorem w352943 {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) : w741981 M θ y (w477221 M i) = y i := by
  unfold w741981
  rw [show (w477221 M i : ℕ) % 2 = 0 by simp only [w477221, Fin.val_mk]; omega, pow_zero,
    mul_one]
  congr 1
  exact Fin.ext (by simp only [w477221, Fin.val_mk]; omega)

private theorem w902217 {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) :
    w741981 M θ y (w513637 M i) = y i * algebraMap k F (θ : k) := by
  unfold w741981
  rw [show (w513637 M i : ℕ) % 2 = 1 by simp only [w513637, Fin.val_mk]; omega, pow_one]
  congr 2
  exact Fin.ext (by simp only [w513637, Fin.val_mk]; omega)

private noncomputable def w383072 (M L : ℕ) (n : 𝓞 k → Fin (L + 1) → ℤ)
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) :
    MvPolynomial (Fin (2 * M + 1 + 1)) ℤ :=
  ∑ l : Fin (L + 1), X (w513637 M b) ^ (l : ℕ) * X (w477221 M b) ^ (L - l) *
    rename (w477221 M) (∑ α ∈ G.support, monomial α (n (G.coeff α) l))

omit [NumberField k] in
private theorem w560480 {M L e : ℕ} (n : 𝓞 k → Fin (L + 1) → ℤ)
    {G : MvPolynomial (Fin (M + 1)) (𝓞 k)} (hG : G.IsHomogeneous e) (b : Fin (M + 1)) :
    (w383072 M L n G b).IsHomogeneous (e + L) := by
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  have hl : (l : ℕ) + (L - l) + e = e + L := by have := l.is_le; omega
  rw [← hl]
  refine ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
    (IsHomogeneous.rename_isHomogeneous
      (IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_))
  exact (hG.degree_eq_sum_deg_support hα).symm

private theorem w213386 {M L N : ℕ} {θ : 𝓞 k} {n : 𝓞 k → Fin (L + 1) → ℤ}
    (hn : ∀ c : 𝓞 k, (N : k) * c = ∑ l, (n c l : k) * (θ : k) ^ (l : ℕ))
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) {F : Type} [Field F]
    [Algebra k F] (y : Fin (M + 1) → F) :
    aeval (w741981 M θ y) (w383072 M L n G b) =
      N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k)) := by
  have w716559 : w741981 M θ y ∘ w477221 M = y := funext (w352943 θ y)
  have key : ∀ c : 𝓞 k,
      ∑ l : Fin (L + 1), ((n c l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) =
        (N : F) * algebraMap k F (algebraMap (𝓞 k) k c) := by
    intro c
    have h := congrArg (algebraMap k F) (hn c)
    simp only [map_mul, map_natCast, map_sum, map_intCast, map_pow] at h
    exact h.symm
  have w462571 : ∀ l : Fin (L + 1), (y b * algebraMap k F (θ : k)) ^ (l : ℕ) * y b ^ (L - l) =
      y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) := by
    intro l
    rw [mul_pow, show y b ^ L = y b ^ (l : ℕ) * y b ^ (L - l) from by
      rw [← pow_add, Nat.add_sub_cancel' l.is_le]]
    ring
  simp only [w383072, map_sum, map_mul, map_pow, aeval_X, aeval_rename, w716559,
    aeval_monomial, w352943, w902217, algebraMap_int_eq, eq_intCast,
    Finsupp.prod]
  rw [aeval_def, eval₂_map, eval₂_eq]
  simp_rw [w462571, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc ∑ l : Fin (L + 1), y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) *
        (((n (G.coeff α) l : ℤ) : F) * ∏ i ∈ α.support, y i ^ α i)
      = y b ^ L * (∏ i ∈ α.support, y i ^ α i) *
          ∑ l : Fin (L + 1),
            ((n (G.coeff α) l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [key]
        simp only [RingHom.coe_comp, Function.comp_apply]
        ring

theorem w439284 : w573405 := by
  intro k _ _ V D θ hθ hgen
  obtain ⟨N, L, hN, w639332⟩ := w983262 θ hgen
  choose n hn using w639332
  refine ⟨N, L, hN, fun G e hG w405861 b => ⟨w383072 V.M L n G b,
    w560480 n hG b, ?_, fun F _ _ y => w213386 hn G b y⟩⟩
  intro x hx j hxj
  obtain ⟨c, hc, w144612⟩ := w405861.2 x hx _ hxj
  have w965683 : algebraMap k V.K (θ : k) ≠ 0 :=
    (map_ne_zero _).2 (by exact_mod_cast hθ)
  let u : k := ((θ : k) ^ (j.val % 2))⁻¹
  have w990265 : (fun i => V.w335257 θ i / V.w335257 θ j) = w741981 V.M θ
      (fun i => algebraMap k V.K u *
        (V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) := by
    funext i
    have h0 := V.w979042 0
    have h1 := V.w979042 ⟨j / 2, by have := j.isLt; omega⟩
    have h2 := V.w979042 ⟨i / 2, by have := i.isLt; omega⟩
    simp only [w335257, w741981, u, map_inv₀, map_pow]
    field_simp
  have hmem : (N : V.K) * (algebraMap k V.K u *
      (V.coord b / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) ^ L * algebraMap k V.K u ^ e ∈
      Algebra.adjoin k (Set.range fun i =>
        V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N)
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ u)
        (Algebra.subset_adjoin (Set.mem_range_self b))) _))
      (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ u) _)
  obtain ⟨s, hs⟩ := (V.w663707 _ _).2 hmem x hxj
  refine ⟨s * c, Ideal.mul_mem_left _ s hc, ?_⟩
  rw [w990265, w213386 hn G b, aeval_def, eval₂_map,
    w709611 _ hG, ← eval₂_map, ← aeval_def, ← w144612, map_mul, hs]
  ring

end w439130.V.w052580
