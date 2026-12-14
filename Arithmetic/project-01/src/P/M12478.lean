import Mathlib
set_option autoImplicit false

namespace w740347.w230289
open MvPolynomial
noncomputable section
variable {k Q ι T : Type} [Field k] [Field Q] [Algebra k Q]

theorem w011106 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (x : ι → A)
    (p : MvPolynomial ι R) : φ (aeval x p) = aeval (fun i => φ (x i)) p :=
  AlgHom.congr_fun (algHom_ext fun i => by simp : φ.comp (aeval x) = aeval _) p
theorem w387345 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] {G : MvPolynomial ι R} {e : ℕ} (h : G.IsHomogeneous e) (c : L)
    (x : ι → L) : aeval (c • x) G = c ^ e * aeval x G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  rw [← h (mem_support_iff.1 m)]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_left_comm]
theorem v439092 {I : Ideal (MvPolynomial ι Q)} (h : ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I) {x : ι → Q} (z : ∀ P ∈ I, aeval x P = 0)
    (c : Q) : ∀ P ∈ I, aeval (c • x) P = 0 := fun P m => by
  rw [← P.sum_homogeneousComponent, map_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [w387345 (homogeneousComponent_isHomogeneous e P), z _ (h P m e), mul_zero]
theorem v246913 (p : MvPolynomial T k) : ∃ (d : ℕ) (G : MvPolynomial (Option T) k), G.IsHomogeneous d ∧
    ∀ (L : Type) [CommRing L] [Algebra k L] (u : Option T → L), u none = 1 → aeval u G = aeval (u ∘ some) p :=
  ⟨p.totalDegree, ∑ e ∈ Finset.range (p.totalDegree + 1), X none ^ (p.totalDegree - e) * rename some (homogeneousComponent e p),
    IsHomogeneous.sum _ _ _ fun e m => by
      convert (isHomogeneous_X_pow none _).mul (homogeneousComponent_isHomogeneous e p).rename_isHomogeneous using 1
      have := Finset.mem_range.1 m
      omega,
    fun L _ _ u h => by
      conv_rhs => rw [← p.sum_homogeneousComponent]
      simp [aeval_rename, h]⟩
theorem v467982 {J : Ideal (MvPolynomial ι k)} {s : Finset T} {c : T → Q} {g : T → MvPolynomial ι k}
    (h : ∑ t ∈ s, C (c t) * map (algebraMap k Q) (g t) ∈ J.map (map (algebraMap k Q))) (φ : Q →ₗ[k] k) : ∑ t ∈ s, φ (c t) • g t ∈ J := by
  classical
  obtain ⟨Λ, e⟩ : ∃ Λ : (Q →ₗ[k] k) → MvPolynomial ι Q → MvPolynomial ι k, ∀ φ G α, (Λ φ G).coeff α = φ (G.coeff α) :=
    ⟨fun φ G => ∑ α ∈ G.support, monomial α (φ (G.coeff α)), fun φ G α => by
      by_cases q : G.coeff α = 0 <;> simp [coeff_sum, coeff_monomial, q]⟩
  have a : ∀ φ G H, Λ φ (G + H) = Λ φ G + Λ φ H := fun φ G H => by ext; simp [e]
  have key : ∀ G ∈ J.map (map (algebraMap k Q)), ∀ φ, Λ φ G ∈ J := fun G m => by
    induction m using Submodule.span_induction with
    | mem G m =>
      obtain ⟨g, m, rfl⟩ := m
      exact fun φ => (congrArg (· ∈ J) (show _ = C (φ 1) * g by
        ext; rw [e, coeff_map, coeff_C_mul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm])).mpr (J.mul_mem_left _ m)
    | zero => exact fun φ => (congrArg (· ∈ J) (show _ = 0 by ext; simp [e])).mpr J.zero_mem
    | add G H _ _ p q => exact fun φ => a φ G H ▸ J.add_mem (p φ) (q φ)
    | smul H G _ p =>
      rw [smul_eq_mul]
      induction H using MvPolynomial.induction_on with
      | C b => exact fun φ => (congrArg (· ∈ J) (by ext; simp [e])).mpr (p (φ ∘ₗ LinearMap.mulLeft k b))
      | add H H' u v => exact fun φ => by rw [add_mul, a]; exact J.add_mem (u φ) (v φ)
      | mul_X H i u => exact fun φ => (congrArg (· ∈ J) (show _ = Λ φ (H * G) * X i by
          ext; rw [mul_right_comm, e, coeff_mul_X', coeff_mul_X', e]; split_ifs <;> simp)).mpr (J.mul_mem_right _ (u φ))
  refine (congrArg (· ∈ J) ?_).mp (key _ h φ)
  ext
  simp [e, coeff_sum, coeff_map, mul_comm (c _), ← Algebra.smul_def, mul_comm (φ _)]
theorem w206806 {A : Type} [CommRing A] [IsDomain A] [Algebra Q A] (φ : A →ₐ[Q] A) {n : ℕ} (d : Algebra.trdeg Q A = n)
    [Algebra.IsAlgebraic (Algebra.adjoin Q (Set.range φ)) A] {a : A} (z : φ a = 0) : a = 0 := by
  obtain ⟨u, l, b⟩ := exists_isTranscendenceBasis_subset (R := Q) (Set.range φ)
  choose x e using fun t : u => l t.2
  have c := b.cardinalMk_eq_trdeg
  have : Finite u := Cardinal.lt_aleph0_iff_finite.1 (by rw [c, d]; exact Cardinal.natCast_lt_aleph0)
  have i : AlgebraicIndependent Q (φ ∘ x) := (funext e : φ ∘ x = _) ▸ b.1
  have := ((AlgebraicIndependent.of_comp φ i).isTranscendenceBasis_of_trdeg_le_of_finite c.ge).isAlgebraic
  by_contra a0
  obtain ⟨⟨r, m⟩, w575353, y, q⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin Q (Set.range x)) a).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero a0)
  obtain ⟨p, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval Q x).le m
  obtain rfl := i.eq_zero_of_aeval_eq_zero p ((w011106 φ x p).symm.trans ((congrArg φ q).trans (by rw [map_mul, z, zero_mul])))
  exact w575353 (Subtype.ext (map_zero _))
variable [Fintype ι]
theorem v202846 {I : Ideal (MvPolynomial ι Q)} [I.IsPrime] {n t δ : ℕ} (d : Algebra.trdeg Q (MvPolynomial ι Q ⧸ I) = n) (δ0 : 0 < δ)
    {F : ι → MvPolynomial ι Q} (m : ∀ P ∈ I, bind₁ F P ∈ I) {G : ι → ι → MvPolynomial ι Q}
    (h : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t) {P : MvPolynomial ι Q} (z : bind₁ F P ∈ I) : P ∈ I := by
  classical
  let φ := Ideal.quotientMapₐ I (bind₁ F) m
  let R := Algebra.adjoin Q (Set.range φ)
  let N := Submodule.span R ((fun α => Ideal.Quotient.mk I (monomial α 1)) '' Set.Iic (Finsupp.equivFunOnFinite.symm fun _ => t + δ))
  have s : ∀ (H : MvPolynomial ι Q) (y), y ∈ N → Ideal.Quotient.mk I (bind₁ F H) * y ∈ N := fun H y q =>
    N.smul_mem ⟨_, Algebra.subset_adjoin ⟨Ideal.Quotient.mk I H, rfl⟩⟩ q
  have key : ∀ e (g : MvPolynomial ι Q), g.IsHomogeneous e → Ideal.Quotient.mk I g ∈ N := fun e => by
    induction e using Nat.strong_induction_on with | _ e ih => ?_
    intro g hg
    rw [g.as_sum, map_sum]
    refine sum_mem fun α q => ?_
    rw [← mul_one (g.coeff α), ← C_mul_monomial, map_mul, ← bind₁_C_right F]
    refine s _ _ (by_contra fun c => ?_)
    obtain ⟨i, l⟩ : ∃ i, t + δ < α i := by_contra fun l => c (Submodule.subset_span ⟨α, fun i => not_lt.1 fun u => l ⟨i, u⟩, rfl⟩)
    obtain ⟨β, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 l.le)
    have w : (Finsupp.single i (t + δ) + β).degree = e := by rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.1 q)
    rw [map_add, Finsupp.degree_single] at w
    rw [monomial_single_add, map_mul, Ideal.Quotient.eq.2 (h i).1, ← map_mul, Finset.sum_mul, map_sum] at c
    exact c (sum_mem fun j _ => by
      rw [mul_comm (G i j), mul_assoc, map_mul, ← bind₁_X_right F j]
      exact s _ _ (ih _ (by omega) _ (((h i).2 j).mul (isHomogeneous_monomial 1 rfl))))
  have : Module.Finite R (MvPolynomial ι Q ⧸ I) := ⟨(congrArg Submodule.FG (show N = ⊤ from eq_top_iff.2 fun y _ => by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← g.sum_homogeneousComponent, map_sum]
    exact sum_mem fun e _ => key e _ (homogeneousComponent_isHomogeneous e g))).mp (Submodule.fg_span ((Set.finite_Iic _).image _))⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1 (w206806 φ d (Ideal.Quotient.eq_zero_iff_mem.2 z))
theorem v720612 [Infinite Q] {I : Ideal (MvPolynomial ι Q)} [I.IsPrime] {κ : ℕ} (d : Algebra.trdeg Q (MvPolynomial ι Q ⧸ I) = (κ + 1 : ℕ))
    (h : ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I) {x : ι → Q} (z : ∀ P ∈ I, aeval x P = 0) {o : ι} (e : x o = 1) :
    ∃ f : Fin κ → ι, AlgebraicIndependent Q fun t : Option (Fin κ) => Ideal.Quotient.mk I (X (t.elim o f)) := by
  classical
  have t : Algebra.adjoin Q (Set.range fun j => Ideal.Quotient.mkₐ Q I (X j)) = ⊤ := by
    rw [Set.range_comp' (Ideal.Quotient.mkₐ Q I), ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mk_surjective
  have : Algebra.IsAlgebraic (Algebra.adjoin Q (Set.range fun j => Ideal.Quotient.mkₐ Q I (X j))) (MvPolynomial ι Q ⧸ I) :=
    ⟨fun a => isAlgebraic_algebraMap (⟨a, t.ge trivial⟩ : Algebra.adjoin Q _)⟩
  obtain ⟨u, l, l', b⟩ := exists_isTranscendenceBasis_between (R := Q) {Ideal.Quotient.mkₐ Q I (X o)} _
    (Set.singleton_subset_iff.2 (Set.mem_range_self (f := fun j => Ideal.Quotient.mkₐ Q I (X j)) o))
    (algebraicIndependent_unique_type_iff.2 (transcendental_iff.2 fun p q => Polynomial.funext fun c => by
      have := v439092 h z c _ (Ideal.Quotient.eq_zero_iff_mem.1 ((Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ Q I) (X o) p).symm.trans q))
      rw [← Polynomial.aeval_algHom_apply] at this
      simpa [e] using this))
  choose j hj using fun t : u => l' t.2
  obtain ⟨ε⟩ := Cardinal.eq.1 ((Cardinal.mk_fin _).trans (b.cardinalMk_eq_trdeg.trans d).symm)
  let η := (finSuccEquiv' (ε.symm ⟨_, l rfl⟩)).symm.trans ε
  refine ⟨fun t => j (η (some t)), (congrArg (AlgebraicIndependent Q ·) (funext ?_)).mp (b.1.comp η η.injective)⟩
  rintro (_ | t)
  exacts [by simp [η], (hj _).symm]
end
end w740347.w230289
