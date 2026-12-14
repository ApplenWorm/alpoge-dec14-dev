import P.M94713

set_option autoImplicit false
open MvPolynomial IsLocalRing
namespace w675311.D.v191352
variable {σ K : Type} [Field K] (O : ValuationSubring K)
theorem v046139 {f : MvPolynomial σ K} (n : f ≠ 0) : ∃ α ∈ f.support, ∃ f₀ : MvPolynomial σ O, f₀.coeff α = 1 ∧ map O.subtype f₀ = (f.coeff α)⁻¹ • f := by
  obtain ⟨α, m, h⟩ := f.support.exists_max_image (fun α => O.valuation (f.coeff α)) (support_nonempty.2 n)
  have z := mem_support_iff.1 m
  obtain ⟨f₀, e⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := (f.coeff α)⁻¹ • f)).2 fun c q => by
    obtain ⟨β, r, rfl⟩ := mem_coeffs_iff.1 q
    refine ⟨⟨(f.coeff α)⁻¹ * f.coeff β, (O.valuation_le_one_iff _).1 ?_⟩, rfl⟩
    rw [map_mul, map_inv₀, inv_mul_le_one₀ (O.valuation.pos_iff.2 z)]
    exact h β (support_smul r)
  exact ⟨α, m, f₀, O.subtype_injective (by rw [← coeff_map, e, coeff_smul, smul_eq_mul, inv_mul_cancel₀ z, map_one]), e⟩
theorem v388347 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (T : Finset (σ →₀ ℕ)) (w : (σ →₀ ℕ) → MvPolynomial σ A) (f : MvPolynomial σ A) :
    map φ (∑ α ∈ T, f.coeff α • w α) = ∑ α ∈ T, (map φ f).coeff α • map φ (w α) := by simp only [map_sum, smul_eq_C_mul, map_mul, map_C, coeff_map]
theorem proj (T : Finset (σ →₀ ℕ)) : ∀ V : Submodule K (MvPolynomial σ K), (∀ f ∈ V, f.support ⊆ T) →
    ∃ w : (σ →₀ ℕ) → MvPolynomial σ O, (∀ α, map O.subtype (w α) ∈ V) ∧ ∀ f ∈ V, ∑ α ∈ T, f.coeff α • map O.subtype (w α) = f := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  intro V s
  obtain rfl | n := eq_or_ne V ⊥
  · exact ⟨0, fun _ => map_zero _, fun f m => by simpa using m.symm⟩
  obtain ⟨f, m, n⟩ := V.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨α, a, f₀, c, e⟩ := v046139 O n
  have m0 : map O.subtype f₀ ∈ V := e ▸ V.smul_mem _ m
  obtain ⟨w, p, q⟩ := ih _ (Finset.erase_ssubset (s f m a)) (V ⊓ LinearMap.ker (lcoeff K α)) fun g r β b => Finset.mem_erase.2 ⟨fun z => mem_support_iff.1 b (z ▸ r.2), s g r.1 b⟩
  refine ⟨Function.update w α (f₀ - ∑ β ∈ T.erase α, f₀.coeff β • w β), fun β => ?_, fun g r => ?_⟩
  · rw [Function.update_apply]
    split_ifs
    exacts [by rw [map_sub, v388347]; exact sub_mem m0 (sum_mem fun β _ => V.smul_mem _ (p β).1), (p β).1]
  have := q (g - g.coeff α • map O.subtype f₀) ⟨sub_mem r (V.smul_mem _ m0), by simp [coeff_map, c]⟩
  rw [← Finset.add_sum_erase _ _ (s f m a), Function.update_self]
  refine (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl (g := fun β => g.coeff β • map O.subtype (w β)) fun β b => by rw [Function.update_of_ne (Finset.ne_of_mem_erase b)])).trans ?_
  simp only [coeff_sub, coeff_smul, sub_smul, smul_assoc, Finset.sum_sub_distrib, ← Finset.smul_sum] at this
  rw [map_sub, v388347, smul_sub]
  linear_combination this
theorem v738735 {m : ℕ} (T : Finset (σ →₀ ℕ)) (hT : ∀ f : MvPolynomial σ K, f.IsHomogeneous m → f.support ⊆ T) (I : Ideal (MvPolynomial σ K)) :
    (∃ G : Fin T.card → MvPolynomial σ O, ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) ∧
    ∀ f : MvPolynomial σ K, f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : MvPolynomial σ O), f₀.IsHomogeneous m ∧ f - C c * map O.subtype f₀ ∈ I ∧
      ∀ g : MvPolynomial σ O, map O.subtype g ∈ I → g.IsHomogeneous m → map (residue O) g ≠ map (residue O) f₀ := by
  obtain ⟨w, p, q⟩ := proj O T (I.restrictScalars K ⊓ homogeneousSubmodule σ K m) fun f h => hT f h.2
  have i := map_injective (σ := σ) O.subtype O.subtype_injective
  have q' : ∀ g : MvPolynomial σ O, map O.subtype g ∈ I → g.IsHomogeneous m → ∑ α ∈ T, g.coeff α • w α = g := fun g a b => i ((v388347 _ T w g).trans (q _ ⟨a, b.map _⟩))
  refine ⟨⟨fun j => w (T.equivFin.symm j), fun f => ⟨fun h => (Submodule.span_le (p := (I.comap (map O.subtype)).restrictScalars O ⊓ homogeneousSubmodule σ O m)).2
    (Set.range_subset_iff.2 fun j => ⟨(p _).1, .of_map O.subtype_injective (p _).2⟩) h, fun h => q' f h.1 h.2 ▸ sum_mem fun α a =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨T.equivFin ⟨α, a⟩, by simp⟩)⟩⟩, fun f h n => ?_⟩
  have v := sum_mem fun α (_ : α ∈ T) => Submodule.smul_mem _ (f.coeff α) (p α)
  have u := q _ v
  generalize e : ∑ α ∈ T, f.coeff α • map O.subtype (w α) = f₁ at v u
  obtain ⟨α, a, f₀, c, e₀⟩ := v046139 O (f := f - f₁) (sub_ne_zero.2 fun z => n (z ▸ v.1))
  refine ⟨(f - f₁).coeff α, f₀, .of_map O.subtype_injective (e₀ ▸ (homogeneousSubmodule σ K m).smul_mem _ (h.sub v.2)), ?_, fun g a b z => ?_⟩
  · rw [e₀, C_mul', smul_inv_smul₀ (mem_support_iff.1 a), sub_sub_cancel]
    exact v.1
  have k : ∑ β ∈ T, f₀.coeff β • w β = 0 := i (by
    simp only [v388347, e₀, coeff_smul, coeff_sub σ _ f f₁, smul_assoc, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, e, u, sub_self, smul_zero, map_zero])
  have := congrArg (map (residue O)) (q' g a b)
  rw [v388347, z, ← v388347, k, map_zero] at this
  simpa [coeff_map, c] using congrArg (·.coeff α) this
theorem w865349 {N : ℕ} {k : Type} [Field k] {H : Ideal (v288669 N k)} (h : ∀ f ∈ H, ∀ m, homogeneousComponent m f ∈ H) : ∃ e, ∀ m, e ≤ m → ∀ f ∈ v609327 H, f.IsHomogeneous m → f ∈ H := by
  obtain ⟨r, t, s⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (v609327 H))
  choose E hE using fun j => show v795985 H (t j) from s.le (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨∑ j, (∑ l, E j l + (t j).totalDegree) + 1, fun m l f q d => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (s.ge q)
  rw [← homogeneousComponent_eq_self d, ← e, map_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_eq_mul, (c j).as_sum, Finset.sum_mul, map_sum]
  refine sum_mem fun α _ => ?_
  by_cases z : ∀ l, α l ≤ E j l
  · rw [homogeneousComponent_eq_zero _ _ (((totalDegree_mul _ _).trans ((add_le_add_left ((totalDegree_monomial_le _ _).trans ((Finsupp.degree_eq_sum α).trans_le (Finset.sum_le_sum fun l _ => z l))) _).trans
      (Finset.single_le_sum (f := fun j => ∑ l, E j l + (t j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))).trans_lt l)]
    exact zero_mem _
  obtain ⟨l, z⟩ := not_forall.1 z
  obtain ⟨β, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (not_le.1 z).le)
  rw [monomial_add_single, mul_assoc]
  exact h _ (H.mul_mem_left _ (hE j l)) m
theorem spec [Finite σ] {A : Type} [CommRing A] [IsLocalRing A] (φ : A →+* K) {x : σ → K} (n : x ≠ 0) : ∃ (O : ValuationSubring K) (φ' : ResidueField A →+* ResidueField O) (x' : σ → ResidueField O),
    x' ≠ 0 ∧ ∀ (f : MvPolynomial σ A) (m : ℕ), f.IsHomogeneous m → eval₂ φ x f = 0 → eval₂ (φ'.comp (residue A)) x' f = 0 := by
  obtain ⟨O, h, lo⟩ := exists_factor_valuationRing φ
  let r : A →+* O := φ.codRestrict O.toSubring h
  have : IsLocalHom r := lo
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have : Nonempty σ := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => O.valuation (x i)
  have p := (O.valuation.pos_iff.2 n).trans_le (hj i)
  let y : σ → O := fun i => ⟨(x j)⁻¹ * x i, (O.valuation_le_one_iff _).1 (by rw [map_mul, map_inv₀, inv_mul_le_one₀ p]; exact hj i)⟩
  refine ⟨O, ResidueField.map r, residue O ∘ y, fun z => one_ne_zero ((map_one (residue O)).symm.trans ((congrArg (residue O) (Subtype.ext (inv_mul_cancel₀ (O.valuation.pos_iff.1 p)).symm)).trans (congrFun z j))),
    fun f m d z => ?_⟩
  have : eval₂ r y f = 0 := O.subtype_injective (by
    rw [eval₂_comp_left, map_zero, ← mul_zero ((x j)⁻¹ ^ m), ← z, eval₂_eq, eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α a => ?_
    rw [← d (mem_support_iff.1 a), mul_left_comm, Finsupp.weight_apply]
    simp [y, r, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.sum])
  rw [ResidueField.map_comp_residue, ← eval₂_comp_left, this, map_zero]
end w675311.D.v191352
