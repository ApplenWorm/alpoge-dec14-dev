import P.M20782
set_option autoImplicit false

namespace w675311.w074002
open MvPolynomial IsLocalRing
open Algebra PreSubmersivePresentation in
theorem flat {A : Type} [CommRing A] {N c : ℕ} (F : Fin c → v288669 N A) {κ : Fin c → Fin N} (inj : Function.Injective κ) (r : v288669 N A ⧸ Ideal.span (Set.range F))
    (e : r = Ideal.Quotient.mk _ (v015178 F id κ)) : Module.Flat A (Localization.Away r) := by
  let P := naive (v := F) κ inj
  let Q := localizationAway (Localization.Away r) r
  have hr : IsUnit (algebraMap _ (Localization.Away r) r) := IsLocalization.Away.algebraMap_isUnit r
  have h : IsUnit (Q.comp P).jacobian := by
    rw [comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def, localizationAway_jacobian]
    refine IsUnit.mul ?_ hr
    have e' : P.jacobian = r := by
      have : P.jacobiMatrix = (Matrix.of fun i j => pderiv (κ j) (F i)).transpose := by
        ext i j : 1
        exact jacobiMatrix_naive _ _ _ _ i j
      rw [jacobian_eq_jacobiMatrix_det, this, Matrix.det_transpose, e]
      rfl
    rwa [e']
  have := (⟨Q.comp P, h⟩ : SubmersivePresentation _ _ _ _).isStandardSmooth
  exact Algebra.Smooth.flat A _
theorem v105279 {A : Type} [CommRing A] [IsDomain A] {N c : ℕ} (F : Fin c → v288669 N A) (κ : Fin c → Fin N) (P : Ideal (v288669 N A)) [P.IsPrime] (h : ∀ i, F i ∈ P)
    (n : v015178 F id κ ∉ P) : ∃ Q : Ideal (v288669 N A), Q.IsPrime ∧ Q ≤ P ∧ gen F ≤ Q ∧ ∀ u, C u ∈ Q → u = 0 := by
  have inj : Function.Injective κ := fun i j e => by_contra fun q => n (by
    have z : v015178 F id κ = 0 := Matrix.det_zero_of_column_eq q fun l => congrArg (pderiv · (F l)) e
    exact z ▸ P.zero_mem)
  obtain ⟨r, e⟩ : ∃ r : v288669 N A ⧸ Ideal.span (Set.range F), r = Ideal.Quotient.mk _ (v015178 F id κ) := ⟨_, rfl⟩
  have := flat F inj r e
  have hk : Ideal.span (Set.range F) ≤ RingHom.ker (algebraMap _ P.ResidueField) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.algebraMap_residueField_eq_zero.2 (h i))
  have hu : IsUnit (Ideal.Quotient.lift _ _ hk r) := by
    rw [e]
    exact Ne.isUnit fun z => n (Ideal.algebraMap_residueField_eq_zero.1 z)
  let g : Localization.Away r →+* P.ResidueField := IsLocalization.Away.lift r hu
  have := RingHom.ker_isPrime g
  obtain ⟨𝔮, le, _, _⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal A)) (q := (RingHom.ker g).under A) (RingHom.ker g) bot_le
  refine ⟨𝔮.comap ((algebraMap _ _).comp (Ideal.Quotient.mk (Ideal.span (Set.range F)))), inferInstance,
    fun a ha => Ideal.algebraMap_residueField_eq_zero.1 ((IsLocalization.Away.lift_eq r hu (Ideal.Quotient.mk _ a)).symm.trans (le ha)), fun a ha => ?_,
    fun u hu => (Ideal.mem_of_liesOver 𝔮 ⊥ u).2 hu⟩
  rw [Ideal.mem_comap, RingHom.comp_apply, (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span (Set.range F))).2 ha, map_zero]
  exact 𝔮.zero_mem
theorem w491813 {K L σ : Type} [Field K] [Field L] [Algebra K L] [Fintype σ] (x : σ → L) (h : MvPolynomial σ L) (n : eval x h ≠ 0) :
    ∃ π : L →ₗ[K] K, ∀ g : MvPolynomial σ K, (∀ α, g.coeff α = π (h.coeff α)) → eval₂ (algebraMap K L) x g ≠ 0 := by
  classical
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis K L
  obtain ⟨i, hi⟩ : ∃ i, ∑ α ∈ h.support, algebraMap K L (b.coord i (h.coeff α)) * ∏ s, x s ^ α s ≠ 0 := by_contra fun q => n (by
    have e : ∀ α ∈ h.support, h.coeff α * ∏ s, x s ^ α s = ∑ i ∈ h.support.biUnion fun α => (b.repr (h.coeff α)).support,
        b i * (algebraMap K L (b.coord i (h.coeff α)) * ∏ s, x s ^ α s) := fun α hα => by
      simp only [← mul_assoc, ← Finset.sum_mul]
      refine congrArg (· * _) ((b.linearCombination_repr _).symm.trans ((Finsupp.linearCombination_apply _ _).trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun α => (b.repr (h.coeff α)).support) hα) (fun i (a : K) => a • b i) fun _ _ => zero_smul _ _).trans ?_)))
      exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
    rw [eval_eq', Finset.sum_congr rfl e, Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, not_not.1 (not_exists.1 q i), mul_zero])
  refine ⟨b.coord i, fun g hg z => hi (Eq.trans ?_ z)⟩
  simp only [← hg]
  exact ((eval₂_eq' _ _ _).trans (Finset.sum_subset (fun α q => mem_support_iff.2 fun w => mem_support_iff.1 q (by rw [hg, w, map_zero])) fun α _ q => by
    rw [notMem_support_iff.1 q, map_zero, zero_mul])).symm
theorem v537254 (fb : w962625) (lp : w504069) : w933728 := by
  intro N c A J _ _ _ _ G w942729 sp l ⟨i₀, u₀⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (algebraMap _ (AlgebraicClosure (ResidueField A))).comp (residue A) := ⟨_, rfl⟩
  obtain ⟨x, on, lx⟩ : ∃ x, w662836 (gen G) φ x ∧ ∑ i, φ (l i) * x i ≠ 0 := by_contra fun q =>
    (u₀.map φ).ne_zero (congrFun (sp _ φ (fun i => φ (l i)) fun x h => by_contra fun z => q ⟨x, h, z⟩) i₀)
  obtain ⟨ι, κ, h₀, hG, n⟩ := w942729 _ φ x on
  rw [eval₂_mul] at n
  have z : ∀ i, eval x (w910061 φ (G ∘ ι) i) = 0 := fun i => (eval_map _ _ _).trans (on.2 _ (Ideal.subset_span ⟨ι i, rfl⟩))
  have m768693 : map φ (v015178 G ι κ) = v015178 (w910061 φ (G ∘ ι)) id κ := (RingHom.map_det _ _).trans (congrArg _ (Matrix.ext fun i j => pderiv_map.symm))
  obtain ⟨P, _, hP⟩ := lp N c _ (w910061 φ (G ∘ ι)) κ x z (by rw [← m768693, eval_map]; exact right_ne_zero_of_mul n)
  have ev : ∀ f ∈ P.comap (map φ), eval₂ φ x f = 0 := fun f hf => by
    obtain ⟨h, a, b⟩ := (hP _).1 hf
    have q : eval x (h * map φ f) = 0 := (Ideal.span_le (I := RingHom.ker (eval x))).2 (Set.range_subset_iff.2 z) b
    rwa [map_mul, mul_eq_zero_iff_left a, eval_map] at q
  obtain ⟨Q, w837989, le, w430843, c0⟩ := v105279 (G ∘ ι) κ (P.comap (map φ)) (fun i => (hP _).2 ⟨1, by simp, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩)
    fun q => right_ne_zero_of_mul n (ev _ q)
  refine ⟨Q, _, w837989, inferInstance, Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (w837989.mem_or_mem (w430843 (hG j))).resolve_left fun q => left_ne_zero_of_mul n (ev _ (le q))),
    le, c0, Ideal.map_le_iff_le_comap.2 fun u hu => ?_, fun q => lx (by simpa using ev _ q), fun f hf => ?_⟩
  · rw [Ideal.mem_comap, Ideal.mem_comap, map_C, hφ, RingHom.comp_apply, (residue_eq_zero_iff u).2 hu, map_zero, C_0]
    exact P.zero_mem
  obtain ⟨h, a, b⟩ := (hP _).1 hf
  obtain ⟨π, hπ⟩ := w491813 (K := ResidueField A) x h a
  have sub : gen (w910061 φ (G ∘ ι)) ≤ ((gen G).map (map (residue A))).map (map (algebraMap _ (AlgebraicClosure (ResidueField A)))) := Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
    rw [w910061, hφ, ← map_map]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨ι i, rfl⟩)))
  obtain ⟨g, g1, g2⟩ := (fb N _ _ _).2.2 Unit Unit (fun _ _ => map (residue A) f) (fun _ => h) π fun _ => by
    rw [Fintype.sum_unique, map_map, ← hφ, mul_comm]
    exact sub b
  have sj := map_surjective (σ := Fin N) (residue A) residue_surjective
  obtain ⟨h', e⟩ := sj (g default)
  refine ⟨h', fun q => hπ _ (g1 default) (by rw [← e, eval₂_map, ← hφ]; exact ev _ q), ?_⟩
  have w := g2 default
  rwa [Fintype.sum_unique, ← e, ← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ sj, ker_map, ker_residue, mul_comm] at w
end w675311.w074002
theorem w675311.w383534 : w675311.w696729 → w675311.w933728 := fun k => w675311.w074002.v537254 k.field k.w631862
