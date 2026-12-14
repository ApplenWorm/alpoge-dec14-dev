module
public import P.M87278
public import P.M29622
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

open TensorProduct
open scoped Pointwise

namespace w729997

universe w

variable {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R] [Algebra.FiniteType A R]

theorem w481076 {g : R} (hg : g ∈ nonZeroDivisors R) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [CommRing k] [Algebra A k], IsUnit (algebraMap A k a) →
      (1 : k) ⊗ₜ[A] g ∈ nonZeroDivisors (k ⊗[A] R) := by
  set I : Ideal R := Ideal.span {g}
  obtain ⟨a, ha, w947021⟩ := w745466 A (R ⧸ I)
  refine ⟨a, ha, fun k _ _ hk ↦ ?_⟩
  let R' := Localization.Away (algebraMap A R a)
  let P := Localization.Away (algebraMap A (R ⧸ I) a)
  have : IsLocalization.Away ((Ideal.Quotient.mkₐ A I) (algebraMap A R a)) P := by
    rw [AlgHom.commutes]; infer_instance
  let f : R' →ₐ[A] P :=
    IsLocalization.Away.mapₐ R' P (Ideal.Quotient.mkₐ A I) (algebraMap A R a)
  have hf : Function.Surjective f :=
    IsLocalization.Away.mapₐ_surjective_of_surjective _ (Ideal.Quotient.mkₐ_surjective A I)
  let g' : R' := algebraMap R R' g
  have hreg : IsSMulRegular R g := fun x y h ↦ by
    have h' : g * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hg _ h')
  have hg' : Function.Injective (LinearMap.mulLeft A g') := hreg.of_flat (S := R')
  have hex : Function.Exact (LinearMap.mulLeft A g') f.toLinearMap := by
    intro y
    constructor
    · intro hy
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A R a)) y
      have hy' : IsLocalization.mk' P (Ideal.Quotient.mkₐ A I r)
          (⟨Ideal.Quotient.mkₐ A I s, by obtain ⟨j, hj⟩ := s.2; exact ⟨j, by rw [← hj, map_pow]⟩⟩ :
            Submonoid.powers ((Ideal.Quotient.mkₐ A I) (algebraMap A R a))) = 0 := by
        simpa [f, IsLocalization.Away.map, IsLocalization.map_mk'] using hy
      obtain ⟨⟨m, n, rfl⟩, hm⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp hy'
      have hmem : (algebraMap A R a) ^ n * r ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa using hm
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hmem
      let c : Submonoid.powers (algebraMap A R a) :=
        ⟨(algebraMap A R a) ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩
      refine ⟨IsLocalization.mk' R' z (s * c), ?_⟩
      simp only [LinearMap.mulLeft_apply, g']
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm g z, hz, mul_comm _ r]
      exact IsLocalization.mk'_cancel r s c
    · rintro ⟨z, rfl⟩
      have : f g' = 0 := by
        simp [f, g', IsLocalization.Away.map, I]
      simp [this]
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat f.toLinearMap hf _ hg' hex k
  have key : ∀ y : k ⊗[A] R', (LinearMap.mulLeft A g').lTensor k y = (1 ⊗ₜ g') * y := by
    intro y
    refine TensorProduct.inductionOn y (fun c z ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [mul_add, h₁, h₂]
  have hφ := w306460 (k := k) (R := R) (R' := R') a hk
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  apply hφ.1
  apply hinj
  rw [map_zero, map_zero, key]
  have := congrArg (Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom A R R')) hx
  simpa [g'] using this

theorem w976098 {w398963 : List R}
    (h : RingTheory.Sequence.IsWeaklyRegular R w398963) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [CommRing k] [Algebra A k], IsUnit (algebraMap A k a) →
      RingTheory.Sequence.IsWeaklyRegular (k ⊗[A] R) (w398963.map fun r ↦ (1 : k) ⊗ₜ[A] r) := by
  obtain ⟨n, hn⟩ : ∃ n, w398963.length = n := ⟨_, rfl⟩
  induction n generalizing R with
  | zero =>
    rw [List.length_eq_zero_iff] at hn
    subst hn
    exact ⟨1, one_ne_zero, fun k _ _ _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨r, w398963, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    rw [List.length_cons, Nat.add_right_cancel_iff] at hn
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at h
    obtain ⟨hr, hrs⟩ := h
    have w477261 : r • (⊤ : Submodule R R) = Ideal.span {r} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    have h₁ : RingTheory.Sequence.IsWeaklyRegular (R ⧸ Ideal.span {r})
        (w398963.map (algebraMap R (R ⧸ Ideal.span {r}))) := by
      rw [RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff]
      exact ((Submodule.quotEquivOfEq _ _ w477261).isWeaklyRegular_congr w398963).mp hrs
    have hr' : r ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ hr (show r • x = r • 0 by simpa using hx)
    obtain ⟨a₁, ha₁, H₁⟩ := w481076 (A := A) hr'
    obtain ⟨a₂, ha₂, H₂⟩ := ih h₁ (by rw [List.length_map, hn])
    refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, fun k _ _ hk ↦ ?_⟩
    rw [map_mul, IsUnit.mul_iff] at hk
    rw [List.map_cons, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨fun x y hxy ↦ ?_, ?_⟩
    · have h' : ((1 : k) ⊗ₜ[A] r) * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]; exact hxy
      exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp (H₁ k hk.1) _ h')
    · have H := H₂ k hk.2
      rw [List.map_map] at H
      let e₀ := Algebra.TensorProduct.tensorQuotientEquiv (R := A) k R k (Ideal.span {r})
      have hI : ((1 : k) ⊗ₜ[A] r) • (⊤ : Submodule (k ⊗[A] R) (k ⊗[A] R)) =
          (Ideal.span {r}).map (Algebra.TensorProduct.includeRight (R := A) (A := k)) := by
        rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top,
          Ideal.map_span, Set.image_singleton]
        rfl
      let e : QuotSMulTop ((1 : k) ⊗ₜ[A] r) (k ⊗[A] R) ≃+ k ⊗[A] (R ⧸ Ideal.span {r}) :=
        (Submodule.quotEquivOfEq _ _ hI).toAddEquiv.trans e₀.symm.toAddEquiv
      have he : ∀ y : k ⊗[A] R, e (Submodule.Quotient.mk y) =
          e₀.symm (Ideal.Quotient.mk ((Ideal.span {r}).map
            (Algebra.TensorProduct.includeRight (R := A) (A := k))) y) := fun _ ↦ rfl
      refine (AddEquiv.isWeaklyRegular_congr (e := e) ?_).mpr H
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun s _ x ↦ ?_
      induction x using Submodule.Quotient.induction_on with
      | H y =>
        rw [← Submodule.Quotient.mk_smul, he, he, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          Function.comp_apply]
        congr 1

end w729997
