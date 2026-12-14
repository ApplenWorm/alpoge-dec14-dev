import Mathlib

set_option autoImplicit false

namespace w581521.v974137.T
open TensorProduct

theorem w223605 {A : Type*} [CommRing A] [IsArtinianRing A] (F : A) : ∃ (n : ℕ) (y : A), F * y * (F * y - 1) = 0 ∧
    F ^ n * (F * y) = F ^ n := by
  obtain ⟨n, g, hg⟩ := IsArtinian.exists_pow_succ_smul_dvd F (1 : A)
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hg
  have it : ∀ j, F ^ n * (F * g) ^ j = F ^ n := fun j => by
    induction j with
    | zero => simp
    | succ j ih => linear_combination (F * g) ^ j * hg + ih
  exact ⟨n, F ^ n * g ^ (n + 1), by linear_combination (F * g ^ (n + 1)) * it (n + 1), by linear_combination it (n + 1)⟩

theorem w765374 {S A : Type*} [CommRing S] [CommRing A] [Algebra S A] {z : A} (h : z * (z - 1) = 0) : IsIntegral S z :=
  ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1), Polynomial.Monic.mul Polynomial.monic_X (Polynomial.monic_X_sub_C (1 : S)), by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_one, h]⟩

theorem w051115 {A κ : Type*} [CommRing A] [Field κ] (ψ : A →+* κ) {F y : A} {n : ℕ} (h : F ^ n * (F * y) = F ^ n) :
    (ψ F = 0 → ψ (F * y) = 0) ∧ (ψ F ≠ 0 → ψ (F * y) = 1) :=
  ⟨fun k => by simp [k], fun k => mul_left_cancel₀ (pow_ne_zero n k) (by rw [← map_pow, ← map_mul, h, mul_one])⟩

variable {R S : Type} (K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem w695590 [Algebra.Smooth R S] {z : S ⊗[R] K} (h : IsIntegral S z) : ∃ e : S, e ⊗ₜ 1 = z := by
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)).2 ⟨_, h⟩
  obtain rfl : (TensorProduct.toIntegralClosure R S K y).1 = z := congrArg Subtype.val hy
  clear hy h
  induction y with
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [add_tmul, map_add, hx, hy]; rfl⟩
  | tmul s a =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := R) (K := K) a.2
    refine ⟨r • s, ?_⟩
    show _ = s ⊗ₜ a.1
    rw [smul_tmul, ← hr, Algebra.algebraMap_eq_smul_one]

omit [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K] in
theorem w184478 [Algebra.Etale R S] : IsArtinianRing (S ⊗[R] K) := by
  have : Module.Finite K (K ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free K _
  have : IsArtinianRing (K ⊗[R] S) := .of_finite K _
  exact (Algebra.TensorProduct.comm R K S).toRingEquiv.isArtinianRing

omit [IsIntegrallyClosed R] in
theorem v735154 [Module.Flat R S] {κ : Type} [Field κ] (φ : S →+* κ) (hφ : ∀ q, φ (algebraMap R S q) = 0 → algebraMap R S q = 0) :
    ∃ ψ : S ⊗[R] K →+* κ, ∀ s, ψ (s ⊗ₜ 1) = φ s := by
  have := φ.domain_nontrivial
  let _ := (φ.comp (algebraMap R S)).toAlgebra
  have inj : Function.Injective (Algebra.ofId R κ) := (injective_iff_map_eq_zero _).mpr fun q h => by_contra fun n =>
    one_ne_zero ((Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) (mem_nonZeroDivisors_of_ne_zero n)).right_eq_zero_of_smul
      ((Algebra.algebraMap_eq_smul_one q).symm.trans (hφ q h)))
  exact ⟨(Algebra.TensorProduct.productMap (⟨φ, fun _ => rfl⟩ : S →ₐ[R] κ) (IsFractionRing.liftAlgHom inj)).toRingHom,
    fun s => Algebra.TensorProduct.productMap_left_apply ..⟩

include K in
theorem w083975 [Algebra.Etale R S] (f : S) : ∃ e : S, ∀ (κ : Type) [Field κ] (φ : S →+* κ),
    (∀ q, φ (algebraMap R S q) = 0 → algebraMap R S q = 0) → (φ f = 0 → φ e = 0) ∧ (φ f ≠ 0 → φ e = 1) := by
  have := w184478 (R := R) (S := S) K
  obtain ⟨n, y, h1, h2⟩ := w223605 (f ⊗ₜ[R] (1 : K))
  obtain ⟨e, he⟩ := w695590 K (w765374 h1)
  refine ⟨e, fun κ _ φ hφ => ?_⟩
  obtain ⟨ψ, hψ⟩ := v735154 K φ hφ
  rw [← hψ e, he, ← hψ f]
  exact w051115 ψ h2

theorem w882712 {A B : Type} [CommRing A] [CommRing B] (β : A →+* B) (c u : A) (h : (Localization.awayMap β c).Etale) :
    (Localization.awayMap β (c * u)).Etale := by
  set S := Localization.Away (algebraMap B (Localization.Away (β c)) (β u))
  have : IsLocalization.Away (β (c * u)) S := map_mul β c u ▸ IsLocalization.Away.mul' (Localization.Away (β c)) S _ _
  have e := (IsLocalization.algEquiv (.powers (β (c * u))) S (Localization.Away (β (c * u))))
  have h1 := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr (.of_isLocalizationAway c)) h)
    (RingHom.etale_algebraMap (S := S).mpr (.of_isLocalizationAway (algebraMap B _ (β u))))) (.of_bijective (f := e.toRingEquiv.toRingHom) e.bijective)
  let _ := (Localization.awayMap β (c * u)).toAlgebra
  let _ := ((Localization.awayMap β (c * u)).comp (algebraMap A _)).toAlgebra
  have : IsScalarTower A (Localization.Away (c * u)) (Localization.Away (β (c * u))) := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale A (Localization.Away (c * u)) := .of_isLocalizationAway (c * u)
  have : Algebra.Etale A (Localization.Away (β (c * u))) := by
    show RingHom.Etale _
    convert h1
    ext a
    exact (show Localization.awayMap β (c * u) (algebraMap A _ a) = algebraMap B _ (β a) from IsLocalization.map_eq ..).trans ((e.commutes _).symm.trans
      (congrArg (fun x => e (algebraMap (Localization.Away (β c)) S x)) (show Localization.awayMap β c (algebraMap A _ a) =
        algebraMap B _ (β a) from IsLocalization.map_eq ..).symm))
  exact .of_restrictScalars A _ _

theorem w355912 {R₁ R A B : Type} [CommRing R₁] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing A] [CommRing B]
    (ρ : R₁ →+* R) (sj : Function.Surjective ρ) (α : R₁ →+* A) (β : A →+* B) (c u : A)
    (h₁ : ((algebraMap A (Localization.Away (c * u))).comp α).Etale) (h₂ : (Localization.awayMap β c).Etale) (f : B) :
    ∃ (N : ℕ) (b : B), ∀ (κ : Type) [Field κ] (φ : B →+* κ), φ (β (c * u)) ≠ 0 → (∀ q, ρ q = 0 → φ (β (α q)) = 0) →
      (∀ q, φ (β (α q)) = 0 → α q ∈ (RingHom.ker ρ).map α) → (φ f = 0 → φ b = 0) ∧ (φ f ≠ 0 → φ b = φ (β (c * u)) ^ N) := by
  set S := Localization.Away (β (c * u))
  have h₃ := w882712 β c u h₂
  have e₃ : ∀ a, Localization.awayMap β (c * u) (algebraMap _ _ a) = algebraMap B S (β a) := fun a => IsLocalization.map_eq ..
  let _ := ((Localization.awayMap β (c * u)).comp ((algebraMap A _).comp α)).toAlgebra
  have : Algebra.Etale R₁ S := RingHom.Etale.stableUnderComposition _ _ h₁ h₃
  let _ := ρ.toAlgebra
  obtain ⟨e, he⟩ := w083975 (R := R) (FractionRing R) ((1 : R) ⊗ₜ[R₁] algebraMap B S f)
  obtain ⟨e, rfl⟩ := Algebra.TensorProduct.includeRight_surjective (R := R₁) (S := R) (T := S) sj e
  obtain ⟨N, b, hb⟩ := IsLocalization.Away.surj (β (c * u)) e
  refine ⟨N, b, fun κ _ φ h0 hk hφ => ?_⟩
  let φ' : S →+* κ := IsLocalization.Away.lift _ (Ne.isUnit h0)
  have e' : ∀ b, φ' (algebraMap B S b) = φ b := IsLocalization.Away.lift_eq _ _
  let _ := (φ'.comp (algebraMap R₁ S)).toAlgebra
  let χ : R →ₐ[R₁] κ := ⟨ρ.liftOfSurjective sj ⟨algebraMap R₁ κ, fun q h => ((congrArg φ' (e₃ _)).trans (e' _)).trans (hk q h)⟩,
    RingHom.liftOfSurjective_comp_apply _ _ _⟩
  let ψ := Algebra.TensorProduct.lift χ (⟨φ', fun _ => rfl⟩ : S →ₐ[R₁] κ) fun _ _ => .all _ _
  have hψ : ∀ s, ψ.toRingHom (1 ⊗ₜ s) = φ' s := fun s => (Algebra.TensorProduct.lift_tmul ..).trans (by simp)
  have mv : ∀ q, algebraMap R (R ⊗[R₁] S) (ρ q) = 1 ⊗ₜ algebraMap B S (β (α q)) := fun q =>
    (Algebra.TensorProduct.tmul_one_eq_one_tmul q).trans (congrArg _ (e₃ _))
  have := he κ ψ.toRingHom fun q h => by
    obtain ⟨q, rfl⟩ := sj q
    rw [mv, hψ, e'] at h
    rw [mv]
    exact Ideal.map_le_iff_le_comap (K := RingHom.ker ((Algebra.TensorProduct.includeRight (R := R₁) (A := R)).toRingHom.comp
      ((algebraMap B S).comp β))).mpr (fun r hr => (mv r).symm.trans (by rw [show ρ r = 0 from hr, map_zero])) (hφ q h)
  rw [Algebra.TensorProduct.includeRight_apply, hψ, hψ, e'] at this
  rw [← e' b, ← hb, map_mul, map_pow, e']
  exact ⟨fun h => by rw [this.1 h, zero_mul], fun h => by rw [this.2 h, one_mul]⟩

end w581521.v974137.T
