import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial IsLocalRing
namespace w341306.w643057

theorem v779970 {A B R : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] [CommRing R] [IsDomain R] [ValuationRing R]
    [IsAlgClosed (FractionRing R)] (f : A →+* R) (s : R →+* A) (hs : ∀ r, f (s r) = r) (Q : Ideal B) [hp : Q.IsPrime]
    (hQ : Q.comap (algebraMap A B) = (maximalIdeal R).comap f) : ∃ g : B →+* R, g.comp (algebraMap A B) = f := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have : Q.LiesOver ((maximalIdeal R).comap f) := ⟨hQ.symm⟩
  obtain ⟨q, hq, _, hl⟩ := Q.exists_ideal_le_liesOver_of_le (p := RingHom.ker f) (q := (maximalIdeal R).comap f)
    fun a ha => by rw [Ideal.mem_comap, RingHom.mem_ker.1 ha]; exact zero_mem _
  let Ω := q.ResidueField
  have w450000 : ∀ a, algebraMap A Ω a = 0 ↔ f a = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply A B Ω, Ideal.algebraMap_residueField_eq_zero, ← Ideal.mem_of_liesOver q (RingHom.ker f), RingHom.mem_ker]
  let j : R →+* Ω := (algebraMap A Ω).comp s
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun r h => (hs r).symm.trans ((w450000 _).1 h)
  have w825404 : ∀ a, j (f a) = algebraMap A Ω a := fun a => by
    rw [← sub_eq_zero]
    change algebraMap A Ω _ - _ = 0
    rw [← map_sub, w450000, map_sub, hs, sub_self]
  let K := FractionRing R
  let _ : Algebra K Ω := (IsFractionRing.lift hj).toAlgebra
  let _ : Algebra A K := ((algebraMap R K).comp f).toAlgebra
  have w934057 : ∀ r, algebraMap K Ω (algebraMap R K r) = j r := IsFractionRing.lift_algebraMap hj
  have : IsScalarTower A K Ω := .of_algebraMap_eq fun a => by rw [← w825404, ← w934057]; rfl
  have : Algebra.QuasiFinite K Ω := .of_restrictScalars A _ _
  have : Module.Finite K Ω := .of_quasiFinite
  have H : ∀ b : B, ∃ r, j r = algebraMap B Ω b := fun b => by
    obtain ⟨z, hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Ω)).2 (algebraMap B Ω b)
    by_cases z0 : z = 0
    · exact ⟨0, by rw [← hz, z0, map_zero, map_zero]⟩
    rcases ValuationRing.isInteger_or_isInteger R z with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r, by rw [← w934057, hr, hz]⟩
    have e : j r * algebraMap B Ω b = 1 := by rw [← w934057, hr, ← hz, ← map_mul, inv_mul_cancel₀ z0, map_one]
    have u : IsUnit r := by
      by_contra h
      have h1 : algebraMap A B (s r) ∈ Q := by rw [← Ideal.mem_comap, hQ, Ideal.mem_comap, hs]; exact h
      have h2 : algebraMap A B (s r) * b - 1 ∈ Q := hq (by
        rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_mul, map_one, ← IsScalarTower.algebraMap_apply]
        exact sub_eq_zero.2 e)
      exact (Ideal.ne_top_iff_one Q).1 hp.ne_top (by simpa using Q.sub_mem (Q.mul_mem_right b h1) h2)
    obtain ⟨r', hr'⟩ := u.exists_left_inv
    exact ⟨r', by rw [← mul_one (j r'), ← e, ← mul_assoc, ← map_mul, hr', map_one, one_mul]⟩
  choose g hg using H
  refine ⟨⟨⟨⟨g, hj ?_⟩, fun a b => hj ?_⟩, hj ?_, fun a b => hj ?_⟩, RingHom.ext fun a => hj ?_⟩
  · rw [hg, map_one, map_one]
  · simp only [map_mul, hg]
  · simp only [map_zero, hg]
  · simp only [map_add, hg]
  · exact (hg _).trans ((IsScalarTower.algebraMap_apply A B Ω a).symm.trans (w825404 a).symm)

open Algebra PreSubmersivePresentation in
theorem v508129 {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (F : ι → MvPolynomial ι A) (u : MvPolynomial ι A)
    (r : MvPolynomial ι A ⧸ Ideal.span (Set.range F)) (e : r = Ideal.Quotient.mk _ (u * (Matrix.of fun q r => pderiv r (F q)).det)) :
    Algebra.Etale A (Localization.Away r) := by
  let P := naive (v := F) id Function.injective_id
  let Q := localizationAway (Localization.Away r) r
  have hr : IsUnit (algebraMap _ (Localization.Away r) r) := IsLocalization.Away.algebraMap_isUnit r
  have h : IsUnit (Q.comp P).jacobian := by
    rw [comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def, localizationAway_jacobian]
    refine IsUnit.mul ?_ hr
    have e' : P.jacobian = Ideal.Quotient.mk _ (Matrix.of fun q r => pderiv r (F q)).det := by
      have : P.jacobiMatrix = (Matrix.of fun q r => pderiv r (F q)).transpose := by
        ext i j : 1
        exact jacobiMatrix_naive _ _ _ _ i j
      rw [jacobian_eq_jacobiMatrix_det, this, Matrix.det_transpose]
      rfl
    rw [e']
    refine isUnit_of_mul_isUnit_right (x := algebraMap _ _ (Ideal.Quotient.mk (Ideal.span (Set.range F)) u)) ?_
    rw [← map_mul, ← map_mul, ← e]
    exact hr
  have := (⟨Q.comp P, h⟩ : SubmersivePresentation _ _ _ _).isStandardSmoothOfRelativeDimension (n := 0) (by simp [Presentation.dimension])
  infer_instance

theorem v003294 {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (F : ι → MvPolynomial ι A) (u : MvPolynomial ι A) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (π : MvPolynomial ι A →+* B), π.comp C = algebraMap A B ∧ (∀ q, π (F q) = 0) ∧
      IsUnit (π u) ∧ ∀ (Ω : Type) [CommRing Ω] (ψ : MvPolynomial ι A →+* Ω), (∀ q, ψ (F q) = 0) →
        IsUnit (ψ (u * (Matrix.of fun q r => pderiv r (F q)).det)) → ∃ g : B →+* Ω, g.comp π = ψ := by
  obtain ⟨r, e⟩ : ∃ r : MvPolynomial ι A ⧸ Ideal.span (Set.range F), r = Ideal.Quotient.mk _ (u * (Matrix.of fun q r => pderiv r (F q)).det) := ⟨_, rfl⟩
  refine ⟨Localization.Away r, inferInstance, inferInstance, v508129 F u r e, (algebraMap _ _).comp (Ideal.Quotient.mk (Ideal.span (Set.range F))), rfl, fun q => ?_, ?_,
    fun Ω _ ψ h hu => ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self q)), map_zero]
  · refine isUnit_of_mul_isUnit_left (y := ((algebraMap _ _).comp (Ideal.Quotient.mk (Ideal.span (Set.range F)))) (Matrix.of fun q r => pderiv r (F q)).det) ?_
    rw [← map_mul, RingHom.comp_apply, ← e]
    exact IsLocalization.Away.algebraMap_isUnit r
  · have hk : Ideal.span (Set.range F) ≤ RingHom.ker ψ := Ideal.span_le.2 (by rintro _ ⟨q, rfl⟩; exact h q)
    have hu' : IsUnit (Ideal.Quotient.lift _ ψ hk r) := by rw [e]; exact hu
    refine ⟨IsLocalization.Away.lift r hu', RingHom.ext fun a => ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    rfl

theorem v044035 (k R ι : Type) [Field k] [Infinite k] [CommRing R] [IsDomain R] [ValuationRing R] [Algebra k R]
    [IsAlgClosed (FractionRing R)] [Fintype ι] [DecidableEq ι] (P : ι → MvPolynomial ι R) (u : MvPolynomial ι R)
    (x₀ : ι → R) (h : IsUnit (eval x₀ (u * (Matrix.of fun q r => pderiv r (P q)).det))) :
    ∃ x : ι → R, (∀ q, eval x (P q) ∈ (algebraMap k R).range) ∧ IsUnit (eval x u) := by
  obtain ⟨B, _, _, _, π, hπ, hF, hu, hB⟩ := v003294 (A := MvPolynomial ι R) (fun q => map C (P q) - C (X q)) (map C u)
  have ev : ∀ (φ : MvPolynomial ι (MvPolynomial ι R) →+* R), (∀ r, φ (C (C r)) = r) → ∀ a, φ (map C a) = eval (fun i => φ (X i)) a := fun φ hφ a => by
    refine RingHom.congr_fun (f := φ.comp (map C)) (ringHom_ext (fun r => ?_) fun i => ?_) a
    · rw [RingHom.comp_apply, map_C, hφ, eval_C]
    · rw [RingHom.comp_apply, map_X, eval_X]
  obtain ⟨y₀, hy⟩ : ∃ y₀ : ι → R, ∀ q, y₀ q = eval x₀ (P q) := ⟨_, fun _ => rfl⟩
  have e0 : ∀ a, eval₂Hom (eval y₀) x₀ (map C a) = eval x₀ a := fun a => by
    rw [ev _ fun r => by rw [eval₂Hom_C, eval_C]]
    simp only [eval₂Hom_X']
  obtain ⟨g₀, hg₀⟩ := hB R (eval₂Hom (eval y₀) x₀) (fun q => by rw [map_sub, e0, eval₂Hom_C, eval_X, hy, sub_self]) (by
    have : (Matrix.of fun q r => pderiv r (map (C : R →+* MvPolynomial ι R) (P q) - C (X q))) =
        (map (C : R →+* MvPolynomial ι R)).mapMatrix (Matrix.of fun q r => pderiv r (P q)) := by
      ext q r : 1
      simp [pderiv_map]
    rw [this, ← RingHom.map_det, ← map_mul, e0]
    exact h)
  have g1 : g₀.comp (algebraMap _ B) = eval y₀ := by rw [← hπ, ← RingHom.comp_assoc, hg₀, eval₂Hom_comp_C]
  have op := (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := MvPolynomial ι R) (S := B)).isOpen_range
  have m0 : PrimeSpectrum.comap (eval y₀) (closedPoint R) ∈ Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial ι R) B)) :=
    ⟨PrimeSpectrum.comap g₀ (closedPoint R), by rw [← g1]; rfl⟩
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open m0 op
  have w398963 : ∀ y : ι → R, eval (residue R ∘ y) (map (residue R) a) = residue R (eval y a) := fun y => (map_eval _ _ _).symm
  obtain ⟨c, hc⟩ : ∃ c : ι → k, eval (algebraMap k R ∘ c) a ∉ maximalIdeal R := by
    by_contra! hc
    have z : map (residue R) a = 0 := funext_set (fun _ => Set.range ((residue R).comp (algebraMap k R)))
      (fun _ => Set.infinite_range_of_injective (RingHom.injective _)) fun x hx => by
        choose c e using fun i => hx i trivial
        rw [show x = residue R ∘ algebraMap k R ∘ c from funext fun i => (e i).symm, w398963, map_zero, residue_eq_zero_iff]
        exact hc c
    refine ha ((residue_eq_zero_iff (eval y₀ a)).1 ?_)
    rw [← w398963, z, map_zero]
  obtain ⟨Q, hQ⟩ := hsub (a := PrimeSpectrum.comap (eval (algebraMap k R ∘ c)) (closedPoint R)) hc
  obtain ⟨g, hg⟩ := v779970 (eval (algebraMap k R ∘ c)) C (fun r => eval_C r) Q.asIdeal (congrArg PrimeSpectrum.asIdeal hQ)
  have gc : ∀ a, (g.comp π) (C a) = eval (algebraMap k R ∘ c) a := fun a => by rw [← hg, ← hπ]; rfl
  have e1 := ev (g.comp π) fun r => by rw [gc, eval_C]
  refine ⟨fun i => (g.comp π) (X i), fun q => ⟨c q, ?_⟩, ?_⟩
  · have : (g.comp π) (map C (P q) - C (X q)) = 0 := by rw [RingHom.comp_apply, hF, map_zero]
    rw [map_sub, e1, gc, eval_X, sub_eq_zero] at this
    exact this.symm
  · rw [← e1]
    exact hu.map g

end w341306.w643057
