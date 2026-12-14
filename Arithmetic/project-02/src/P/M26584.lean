module
public import P.M16869

@[expose] public section

noncomputable section
namespace w439130.V.v801307
open MvPolynomial NumberField Module w351061 w439130.w966260.v542217 Height
open w439130.v896959 (w168457 w627752)

namespace w817985

section Height
variable {F : Type} [Field F] [NumberField F]

theorem w570976 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

theorem w695033 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

theorem w158926 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

theorem w658758 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

theorem w080101 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := w570976 (F := F)
  have h := logHeight₁_add_le x y
  rw [w695033] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem w212495 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

theorem w120988 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

theorem w879351 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := w748277 x y⁻¹
  rwa [w212495] at h

theorem w644862 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, w158926, le_refl]
  | succ n ih =>
    push_cast
    have h := w080101 (n : F) 1
    rw [w658758] at h
    linarith

theorem w602686 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact w644862 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, w120988]
    exact w644862 _

end Height

theorem w477509 {V : Type} (P : MvPolynomial V ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : V → F) (L : ℝ), 0 ≤ L → (∀ v, ht (x v) ≤ L) →
      ht (eval₂ (Int.castRingHom F) x P) ≤ A * (L + 1) := by
  have w463900 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ x L hL _ => ?_⟩
    rw [eval₂_C, eq_intCast]
    have h := w602686 (F := F) a
    have h1 : (a.natAbs : ℝ) * Real.log 2 ≤ a.natAbs * Real.log 2 * (L + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  | add p q hp hq =>
    obtain ⟨w119390, w942459, hp⟩ := hp
    obtain ⟨w138673, w511940, hq⟩ := hq
    refine ⟨w119390 + w138673 + Real.log 2, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_add]
    have h := w080101 (eval₂ (Int.castRingHom F) x p) (eval₂ (Int.castRingHom F) x q)
    have h1 := hp F x L hL hx
    have h2 := hq F x L hL hx
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right w463900 (by linarith)
    linear_combination h + h1 + h2 + h3
  | mul_X p v hp =>
    obtain ⟨w119390, w942459, hp⟩ := hp
    refine ⟨w119390 + 1, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_mul, eval₂_X]
    have h := w748277 (eval₂ (Int.castRingHom F) x p) (x v)
    have h1 := hp F x L hL hx
    have h2 := hx v
    linear_combination h + h1 + h2

theorem w012106 {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht (w021680 c x P) ≤ A * (L + 1) := by
  obtain ⟨A, w671926, hA⟩ := w477509 P
  refine ⟨A, w671926, fun F _ _ c x L hL hc hx => hA F (Sum.elim c x) L hL ?_⟩
  rintro (g | l)
  exacts [hc g, hx l]

theorem w396905 {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L → ht (w930919 c x ϑ P) ≤ A * (L + 1) := by
  have w463900 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, w671926, hA⟩ := w012106 a
    refine ⟨A, w671926, fun F _ _ c x ϑ L hL hc hx _ => ?_⟩
    unfold w930919
    rw [Polynomial.eval₂_C]
    exact hA F c x L hL hc hx
  | add p q hp hq =>
    obtain ⟨w119390, w942459, hp⟩ := hp
    obtain ⟨w138673, w511940, hq⟩ := hq
    refine ⟨w119390 + w138673 + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx w370961 => ?_⟩
    have e : w930919 c x ϑ (p + q) = w930919 c x ϑ p + w930919 c x ϑ q := by
      unfold w930919; rw [Polynomial.eval₂_add]
    rw [e]
    have h := w080101 (w930919 c x ϑ p) (w930919 c x ϑ q)
    have h1 := hp F c x ϑ L hL hc hx w370961
    have h2 := hq F c x ϑ L hL hc hx w370961
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right w463900 (by linarith)
    linear_combination h + h1 + h2 + h3
  | monomial m a hp =>
    obtain ⟨A, w671926, hA⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx w370961 => ?_⟩
    have e : w930919 c x ϑ (Polynomial.C a * Polynomial.X ^ (m + 1)) =
        w930919 c x ϑ (Polynomial.C a * Polynomial.X ^ m) * ϑ := by
      unfold w930919
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_succ, mul_assoc]
    rw [e]
    have h := w748277 (w930919 c x ϑ (Polynomial.C a * Polynomial.X ^ m)) ϑ
    have h1 := hA F c x ϑ L hL hc hx w370961
    linear_combination h + h1 + w370961

theorem w648566 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S} {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]

theorem w371208 {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have w795580 : a.degree ≤ D := (w648566 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel w795580]]
  ring

theorem w890621 {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (w021680 c x P) = w021680 (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold w021680
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1

theorem w062239 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : w094771 I c) (N : ℕ) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R) (hu : s N * u = 1) :
    w094771 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := w371208 (Int.castRingHom F) P D le_rfl (N : F) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * (N : 𝓞 F) ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have w966046 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_natCast, map_intCast, eq_intCast, hy]
  have hR := w371208 (Int.castRingHom R) P D le_rfl (s N) fun g => u * s (y g)
  have w324854 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s N ^ (D - a.degree) * ∏ i, (s N * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [w324854, w966046, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s N ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem w302894 {σ F : Type} [Fintype σ] [Field F] [NumberField F] (w727006 : w291650) {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : w094033 κ r P) : w739731 κ r t := by
  classical
  obtain ⟨H, w152520, w725063, w069535, w189446⟩ := h
  have w795580 : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun w713276 => (mem_support_iff.mp ha) (w725063.coeff_eq_zero w713276)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [w795580 a ha, hab] at h1
      rw [w795580 b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with w837062
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b = algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [w837062, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha w713276 => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => w713276 (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp w152520
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((w727006 F).2 (H.coeff a0) 0).2.2.2.1).trans (w069535 a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [w837062, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha w713276 => ?_, coeff_monomial, ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => w713276 (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← w795580 a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, w817985.w158926]; exact hr
    · rw [h]; exact (((w727006 F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (w069535 a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, w837062, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod, Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← w795580 a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [w189446, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 := fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')

theorem w980571 {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : v810589 ι φ → F) (D : F) (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    w604323 A x D B j s = (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (v810589.v796865 f s) ^ A / (B f / D) := by
  classical
  unfold w604323
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

theorem w154764 (N : ℕ) (h : 0 < N) : v023688 (N : ℤ) = Real.log N := by
  show Real.log (max 1 |((N : ℤ) : ℝ)|) = _
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast h)]

end w817985

end w439130.V.v801307
