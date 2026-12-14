module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField MvPolynomial

section w768123

variable {σ R A : Type*} [CommRing R] [CommRing A]

private noncomputable def w456649 (p : MvPolynomial σ R) (i : σ) (n : ℕ) :
    MvPolynomial σ R :=
  ∑ α ∈ p.support, monomial α (p.coeff α) * X i ^ (n - α.degree)

private theorem w494384 (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) : (w456649 p i n).IsHomogeneous n := by
  classical
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have h := (isHomogeneous_monomial (d := α) (p.coeff α) rfl).mul
    (isHomogeneous_X_pow i (n - α.degree))
  rwa [Nat.add_sub_cancel' hα'] at h

private theorem w718998 (α : σ →₀ ℕ) (s : A) (z : σ → A) :
    (α.prod fun j e => (s * z j) ^ e) = s ^ α.degree * α.prod fun j e => z j ^ e := by
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem w235181 (φ : R →+* A) (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) (s : A) (z : σ → A) (hz : z i = 1) :
    eval₂ φ (fun j => s * z j) (w456649 p i n) = s ^ n * eval₂ φ z p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [w456649, ← coe_eval₂Hom, map_sum, map_mul, map_pow, eval₂Hom_X',
    eval₂Hom_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have hs : s ^ n = s ^ α.degree * s ^ (n - α.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' hα']
  rw [w718998, hz, mul_one, hs]
  ring

end w768123

namespace w596018

variable {k : Type} [Field k] (V : w596018 k)

private theorem w818307 (b : Fin (V.M + 1)) (p : MvPolynomial (Fin (V.M + 1)) k)
    {z : V.X} (hz : z ∈ (V.w667821 b).1) :
    w078076 z (aeval (fun i => V.coord i / V.coord b) p) :=
  (V.w663707 b _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩) z hz

end w596018

private theorem w132292 {Y : Scheme} [IsIntegral Y] {x : Y}
    {c : Y.presheaf.stalk x} {y : Y.functionField} (hc : algebraMap _ _ c = y) (hy : y ≠ 0)
    (hinv : w078076 x y⁻¹) : IsUnit c := by
  obtain ⟨d, hd⟩ := hinv
  have h : c * d = 1 := IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField (by
    rw [map_mul, map_one, hc, hd, mul_inv_cancel₀ hy])
  exact isUnit_iff_exists_inv.2 ⟨d, h⟩

theorem w001613 : w378706 := by
  intro k _ _ V D x hx
  classical
  obtain ⟨b₀, hx₀⟩ := V.w531633 x
  have w859824 : x ∉ V.X.zeroLocus (U := (V.w667821 b₀).1) (D.ideal (V.w667821 b₀)) := by
    rwa [← D.mem_support_iff_of_mem hx₀]
  obtain ⟨f, w162464, hfx⟩ : ∃ f ∈ D.ideal (V.w667821 b₀), x ∈ V.X.basicOpen f := by
    by_contra h
    push Not at h
    exact w859824 ((Scheme.mem_zeroLocus_iff _ _ _).2 h)
  have : Nonempty (V.w667821 b₀).1 := ⟨⟨x, hx₀⟩⟩
  set w413455 : V.K := V.X.germToFunctionField (V.w667821 b₀).1 f with hfK
  have w732136 : ∀ z (hz : z ∈ (V.w667821 b₀).1),
      algebraMap _ V.K (V.X.presheaf.germ (V.w667821 b₀).1 z hz f) = w413455 := fun z hz =>
    Scheme.algebraMap_germ_eq_germToFunctionField _ hz f
  have hmem : w413455 ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b₀) :=
    (V.w663707 b₀ w413455).1 fun z hz => ⟨_, w732136 z hz⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  replace hP : aeval (fun i => V.coord i / V.coord b₀) P = w413455 := hP
  obtain ⟨⟨β, hβ⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 k)) P.coeffs
  obtain ⟨Q, hQ⟩ :
      C (algebraMap (𝓞 k) k β) * P ∈
        Set.range (MvPolynomial.map (algebraMap (𝓞 k) k)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
    obtain ⟨α, hα, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ha
    rw [coeff_C_mul]
    have w713276 : P.coeff α ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, coeff_C_mul, h0, mul_zero] at hα
      exact hα rfl
    obtain ⟨r, hr⟩ := hint _ (MvPolynomial.coeff_mem_coeffs _ w713276)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  have w814361 : algebraMap (𝓞 k) k β ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (𝓞 k) k)]
    exact nonZeroDivisors.ne_zero hβ
  set w304611 : V.K := algebraMap k V.K (algebraMap (𝓞 k) k β) with w413635
  have w698990 : w304611 ≠ 0 := (map_ne_zero _).2 w814361
  set n := Q.totalDegree
  have heval : ∀ m, n ≤ m → ∀ b : Fin (V.M + 1),
      aeval (fun i => V.coord i / V.coord b)
          ((w456649 Q b₀ m).map (algebraMap (𝓞 k) k)) =
        (V.coord b₀ / V.coord b) ^ m * (w304611 * w413455) := by
    intro m hm b
    have w990265 : (fun i => V.coord i / V.coord b) =
        fun i => V.coord b₀ / V.coord b * (V.coord i / V.coord b₀) := by
      funext i
      field_simp [V.w979042 b, V.w979042 b₀]
    rw [aeval_def, eval₂_map, w990265, w235181 _ _ _ hm _ _
      (div_self (V.w979042 b₀)), ← eval₂_map, ← aeval_def, hQ, map_mul, aeval_C, hP]
  have hG : (w456649 Q b₀ (n + 1)).IsHomogeneous (n + 1) :=
    w494384 Q b₀ (Nat.le_succ n)
  have w260394 : ∀ b z, z ∈ (V.w667821 b).1 → w078076 z w304611 := fun b z hz => by
    simpa [aeval_C, w413635] using V.w818307 b (C (algebraMap (𝓞 k) k β)) hz
  refine ⟨w456649 Q b₀ (n + 1), n + 1, hG, ⟨⟨n + 1, hG⟩, fun z hz b hzb => ?_⟩,
    fun b hxb => ?_⟩
  · obtain ⟨cs, hcs⟩ := (V.w483615 b z).1 hzb b₀
    by_cases w453528 : z ∈ (V.w667821 b₀).1
    · have w023101 := (D.mem_support_iff_of_mem w453528).1 hz
      have hfz : V.X.presheaf.germ (V.w667821 b₀).1 z w453528 f ∈
          IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ← Scheme.mem_basicOpen _ _ z w453528]
        exact (Scheme.mem_zeroLocus_iff _ _ _).1 w023101 f w162464
      obtain ⟨cβ, w690522⟩ := w260394 b z hzb
      refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.w667821 b₀).1 z w453528 f,
        Ideal.mul_mem_left _ _ hfz, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, w690522, w732136, mul_assoc]
    · have w715350 : cs ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨d, hd⟩ := hu.exists_right_inv
        apply w453528
        refine (V.w483615 b₀ z).2 fun i => ?_
        obtain ⟨e, he⟩ := (V.w483615 b z).1 hzb i
        refine ⟨e * d, ?_⟩
        have hd' : algebraMap _ V.K d = V.coord b / V.coord b₀ := by
          have h1 : algebraMap _ V.K cs * algebraMap _ V.K d = 1 := by
            rw [← map_mul, hd, map_one]
          rw [hcs] at h1
          rw [eq_div_iff (V.w979042 b₀)]
          field_simp [V.w979042 b, V.w979042 b₀] at h1
          linear_combination h1
        rw [map_mul, he, hd']
        field_simp [V.w979042 b, V.w979042 b₀]
      obtain ⟨c₂, hc₂⟩ :=
        V.w818307 b ((w456649 Q b₀ n).map (algebraMap (𝓞 k) k)) hzb
      refine ⟨cs * c₂, Ideal.mul_mem_right _ _ w715350, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, hcs, hc₂, heval n le_rfl b, pow_succ]
      ring
  · obtain ⟨cs, hcs⟩ := (V.w483615 b x).1 hxb b₀
    obtain ⟨cβ, w690522⟩ := w260394 b x hxb
    have hus : IsUnit cs := w132292 hcs
      (div_ne_zero (V.w979042 b₀) (V.w979042 b)) (by
        rw [inv_div]; exact (V.w483615 b₀ x).1 hx₀ b)
    have w917572 : IsUnit cβ := w132292 w690522 w698990 (by
      simpa [aeval_C, w413635, map_inv₀] using
        V.w818307 b (C (algebraMap (𝓞 k) k β)⁻¹) hxb)
    have huf : IsUnit (V.X.presheaf.germ (V.w667821 b₀).1 x hx₀ f) :=
      (Scheme.mem_basicOpen _ _ x hx₀).1 hfx
    refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.w667821 b₀).1 x hx₀ f,
      ((hus.pow _).mul w917572).mul huf, ?_⟩
    rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, w690522, w732136, mul_assoc]

end w439130.V.w052580
