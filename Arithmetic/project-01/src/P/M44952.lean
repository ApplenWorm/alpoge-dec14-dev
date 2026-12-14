module
public import P.M67321
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Module.LocalizedModule.Away

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.v587466 TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem w690626 {M M' N N' : Type*} [AddCommGroup M] [Module B M] [AddCommGroup M']
    [Module B M'] [AddCommGroup N] [Module B N] [AddCommGroup N'] [Module B N'] (f : M →ₗ[B] M')
    (f' : N →ₗ[B] N') (x : M ⊗[B] N) : f.rTensor N' (f'.lTensor M x) = f'.lTensor M' (f.rTensor N x) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor]

theorem w569941 {A N : Type*} [CommRing A] [Algebra B A] [AddCommGroup N] [Module B N]
    (a : A) (t : A ⊗[B] N) : a • t = (LinearMap.mulLeft B a).rTensor N t := by
  induction t with
  | tmul x n => simp [TensorProduct.smul_tmul']
  | add x z hx hz => rw [smul_add, hx, hz, map_add]

theorem w643654 {A : Type} [CommRing A] [Algebra B A] (a : A)
    [Module.Flat B (Localization.Away a)] (I : Ideal B) {η : A ⊗[B] I}
    (hη : I.subtype.lTensor A η = 0) : ∃ k : ℕ, (LinearMap.mulLeft B (a ^ k)).rTensor I η = 0 := by
  let g : A →ₗ[A] Localization.Away a := Algebra.linearMap A (Localization.Away a)
  have hg : IsLocalizedModule.Away a (AlgebraTensorModule.rTensor B I g) := inferInstance
  have h0 : AlgebraTensorModule.rTensor B I g η = AlgebraTensorModule.rTensor B I g 0 := by
    rw [map_zero]
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := Localization.Away a) _
      (Submodule.injective_subtype I)
    rw [map_zero]
    have h : ∀ t : A ⊗[B] I, I.subtype.lTensor (Localization.Away a) (AlgebraTensorModule.rTensor B I g t) =
        AlgebraTensorModule.rTensor B B g (I.subtype.lTensor A t) := by
      intro t
      induction t with
      | tmul x n => simp
      | add x z hx hz => simp only [map_add, hx, hz]
    rw [h, hη, map_zero]
  obtain ⟨k, hk⟩ := IsLocalizedModule.Away.exists_of_eq (f := AlgebraTensorModule.rTensor B I g) a h0
  refine ⟨k, ?_⟩
  rw [← w569941, hk, smul_zero]

theorem w811098 [Fintype ι] [LinearOrder ι] {y : ι → K}
    (hy : ∀ a, y a ≠ 0) (hg : w371276 B y) (hs : ∀ c, Algebra.Smooth B (w667821 B y c)) {m : ℕ}
    (h : ∀ (B' : Type) [CommRing B'] [Algebra B B'],
      v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (v100749.w058857 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) 0 m) : Module.Flat B (w189907 B y m) := by
  classical
  set 𝔞 := RingHom.ker (aeval (R := B) y)
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  let π : homogeneousSubmodule ι B m →ₗ[B] w189907 B y m :=
    LinearMap.codRestrict (w189907 B y m) ((aeval y).toLinearMap ∘ₗ (homogeneousSubmodule ι B m).subtype)
      fun p => w771575.2 ⟨p, (mem_homogeneousSubmodule m p.1).1 p.2, rfl⟩
  have hπ : Function.Surjective π := by
    rintro ⟨s, hs'⟩
    obtain ⟨G, hG, rfl⟩ := w771575.1 hs'
    exact ⟨⟨G, (mem_homogeneousSubmodule m G).2 hG⟩, rfl⟩
  let e : homogeneousSubmodule ι B m →ₗ[B] MvPolynomial ι B ⧸ 𝔞 :=
    (Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ (homogeneousSubmodule ι B m).subtype
  let ρ₀ : MvPolynomial ι B →ₗ[B] w189907 B y m :=
    LinearMap.codRestrict (w189907 B y m) ((aeval y).toLinearMap ∘ₗ homogeneousComponent m)
      fun p => w771575.2 ⟨_, homogeneousComponent_isHomogeneous m p, rfl⟩
  have w150613 : 𝔞.restrictScalars B ≤ LinearMap.ker ρ₀ := fun p hp =>
    Subtype.ext (hg p ((RingHom.mem_ker).1 hp) m)
  let ρ : MvPolynomial ι B ⧸ 𝔞 →ₗ[B] w189907 B y m :=
    (𝔞.restrictScalars B).liftQ ρ₀ w150613 ∘ₗ (Submodule.Quotient.restrictScalarsEquiv B 𝔞).symm.toLinearMap
  have w194284 : ρ ∘ₗ e = π := by
    refine LinearMap.ext fun p => Subtype.ext ?_
    change aeval y (homogeneousComponent m (p : MvPolynomial ι B)) = aeval y (p : MvPolynomial ι B)
    rw [homogeneousComponent_of_mem p.2]
    simp
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  obtain ⟨θ, rfl⟩ := LinearMap.rTensor_surjective I hπ ξ
  set η := e.rTensor I θ with hη
  have w458178 : I.subtype.lTensor _ η = 0 := by
    rw [hη, ← w690626]
    have h1 : π.rTensor B (I.subtype.lTensor _ θ) = 0 := by rw [w690626]; exact hξ
    obtain ⟨p, hp⟩ : ∃ p, (TensorProduct.rid B _).symm p = I.subtype.lTensor _ θ :=
      ⟨_, (TensorProduct.rid B _).symm_apply_apply _⟩
    rw [← hp, TensorProduct.rid_symm_apply, LinearMap.rTensor_tmul] at h1 ⊢
    have hp0 : π p = 0 := by simpa using congrArg (TensorProduct.rid B _) h1
    have hp1 : e p = 0 := by
      change Ideal.Quotient.mk 𝔞 (p : MvPolynomial ι B) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 (congrArg Subtype.val hp0))
    rw [hp1, zero_tmul]
  have hk : ∀ c, ∃ k : ℕ, (LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c) ^ k)).rTensor I η = 0 :=
    fun c => by
      have := w668454 hy hg c (hs c)
      exact w643654 _ I w458178
  let j : I →ₗ[B] Unit →₀ TrivSqZeroExt B I := Finsupp.lsingle () ∘ₗ TrivSqZeroExt.inrHom B I
  let r : (Unit →₀ TrivSqZeroExt B I) →ₗ[B] I := TrivSqZeroExt.sndHom B I ∘ₗ Finsupp.lapply ()
  have hrj : r ∘ₗ j = LinearMap.id := by
    ext x
    simp [r, j]
  set ζ := j.lTensor _ η with hζ
  have w396909 : ζ = 0 := by
    obtain ⟨N', b, -, hb⟩ := h (TrivSqZeroExt B I) 0 (fun _ => ζ)
      (fun J _ => by
        rw [mul_zero, add_zero]
        exact ⟨j.lTensor _ θ, w690626 e j θ⟩)
      (fun J w513829 => by
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 w513829
        obtain ⟨k, hk⟩ := hk c
        refine ⟨k, ?_⟩
        simp only [v100749.w540970, v100749.w587209, v100749.w266051, Finset.sum_singleton,
          Finset.sort_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          pow_zero, Finset.filter_singleton, lt_irrefl, ite_false, Finset.card_empty,
          one_smul, Module.End.one_apply]
        rw [LinearMap.rTensor_pow, LinearMap.pow_mulLeft, hζ, w690626, hk, map_zero])
    simpa [v100749.w540970, v100749.w587209] using hb ∅ rfl
  have w387727 : η = 0 := by
    have h2 := congrArg (r.lTensor _) w396909
    rwa [map_zero, hζ, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hrj, LinearMap.lTensor_id,
      LinearMap.id_apply] at h2
  rw [← w194284, LinearMap.rTensor_comp, LinearMap.comp_apply, ← hη, w387727, map_zero]

theorem w133229 [IsNoetherianRing B] [Fintype ι] [LinearOrder ι] {y : ι → K}
    (hy : ∀ a, y a ≠ 0) (hg : w371276 B y) (hs : ∀ c, Algebra.Smooth B (w667821 B y c)) {m : ℕ}
    (h : ∀ (B' : Type) [CommRing B'] [Algebra B B'],
      v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (v100749.w058857 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) 0 m) : Module.Projective B (w189907 B y m) := by
  have : Module.Finite B (w189907 B y m) := Module.Finite.iff_fg.2 (w956448 y m)
  have := Module.finitePresentation_of_finite B (w189907 B y m)
  have := w811098 hy hg hs h
  exact Module.Flat.projective_of_finitePresentation

end w439130.w611278
