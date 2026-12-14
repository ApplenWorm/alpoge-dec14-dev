module
public import P.M60378
public import P.M16429
public import P.M21337
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section
namespace w387988.w430892.w578328
open MvPolynomial TensorProduct w473788

private def w742773 {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F) (G : MvPolynomial σ A) :
    MvPolynomial σ F :=
  ∑ α ∈ G.support, monomial α (f (G.coeff α))

private theorem w239768 {σ F A T : Type} [Field F] [Field A] [Algebra F A] [CommRing T] [Algebra F T]
    (f : A →ₗ[F] F) (G : MvPolynomial σ A) (y : σ → T) :
    aeval y (w742773 f G) = ∑ α ∈ G.support, algebraMap F T (f (G.coeff α)) * α.prod fun l k => y l ^ k := by
  simp [w742773, map_sum, aeval_monomial]

private theorem w878239 {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F)
    (G : MvPolynomial σ A) (c : σ → F) :
    aeval c (w742773 f G) = f (aeval (fun l => algebraMap F A (c l)) G) := by
  rw [w239768]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have w728137 : (α.prod fun l k => algebraMap F A (c l) ^ k) = algebraMap F A (α.prod fun l k => c l ^ k) := by
    simp [Finsupp.prod, map_prod, map_pow]
  rw [w728137, mul_comm (G.coeff α), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

private theorem w708855 {σ F A B C : Type} [Field F] [Field A] [Field B] [Field C] [Algebra F A]
    [Algebra F B] [Algebra F C] (i : A →ₐ[F] C) (j : B →ₐ[F] C) (G : MvPolynomial σ A) (y : σ → B)
    (h : ∀ β, aeval y (w742773 ((Module.Basis.ofVectorSpace F A).coord β) G) = 0) :
    aeval (fun l => j (y l)) (map (i : A →+* C) G) = 0 := by
  classical
  set b := Module.Basis.ofVectorSpace F A
  set T : A ⊗[F] B := ∑ α ∈ G.support, G.coeff α ⊗ₜ (α.prod fun l k => y l ^ k) with hT
  have h0 : TensorProduct.equivFinsuppOfBasisLeft b T = 0 := by
    ext β
    have := h β
    rw [w239768] at this
    simpa [hT, map_sum, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def] using this
  have w404670 : T = 0 := (TensorProduct.equivFinsuppOfBasisLeft b).injective (by rw [h0, map_zero])
  have w728137 := congrArg (Algebra.TensorProduct.productMap i j) w404670
  rw [map_zero] at w728137
  rw [← w728137]
  conv_lhs => rw [G.as_sum]
  simp [hT, map_sum, aeval_monomial, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.prod, map_prod, map_pow]
  exact eval₂_eq _ _ _

variable (S : w192698) {K L M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]

private def pull (q : MvPolynomial (Fin (S.r + 1)) S.E) (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    MvPolynomial (Fin (S.r + 1)) K :=
  aeval (fun l => aeval (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)) q

private theorem w864008 {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (Ψ : MvPolynomial (Fin (S.r + 1)) K →ₐ[S.E] A) (q : MvPolynomial (Fin (S.r + 1)) S.E)
    (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    Ψ (pull S q ξ j₀) =
      aeval (fun l => aeval (Sum.elim (fun m => Ψ (C (ξ m))) fun m => Ψ (X m)) (S.G.law j₀ l)) q := by
  rw [pull, ← w883088.w075495]
  refine congrArg (fun w => aeval w q) (funext fun l => ?_)
  have := w883088.w075495 (Ψ.restrictScalars S.k) (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)
  rw [AlgHom.restrictScalars_apply] at this
  rw [← this]
  refine congrArg (fun w => aeval w (S.G.law j₀ l)) (funext fun s => ?_)
  cases s <;> rfl

private theorem w559775 {P : S.G.v294081 K} {b : S.G.v294081 S.E} (hb : b ∈ S.w885065 P) :
    P.w440010 S.E (P + S.const K b) := by
  have h0 : S.w785189 (S.w213036 P) P := (S.w223748 P P).2 fun q e hq h => h
  have h1 := w595768.w226524 S h0 b
  refine (S.w223748 P _).1 fun q e hq w307406 => h1 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  exact w307406 _ ((S.w594019 P b).1 hb p hp)

theorem w876865 (P : S.G.v294081 K) (δ : S.G.v294081 L)
    (hδ : S.w785189 (S.w885065 P) δ) (i : K →ₐ[S.E] M) (j : L →ₐ[S.E] M) :
    P.w440010 S.E (S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ) := by
  classical
  have w472162 : S.w785189 (S.w885065 P) (-δ) := by
    intro q e hq w307406
    have h := w052364.w936015 S hδ (-1) q e hq (by
      rintro _ ⟨p, hp, rfl⟩
      exact w307406 _ (zsmul_mem hp _))
    simpa using h
  set ξ := P.1.rep
  set y := (-δ).1.rep
  have w256073 : (S.G.map S.homogeneous (i.restrictScalars S.k) P).v753664 fun l => i (ξ l) :=
    S.G.w508735 S.homogeneous _ (v294081.w627354 P)
  have w845363 : (S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).v753664 fun l => j (y l) :=
    S.G.w508735 S.homogeneous _ (v294081.w627354 (-δ))
  obtain ⟨j₀, l₀, hjl⟩ := S.G.complete M _ _ _ _ w256073 w845363
  have w721131 : (S.G.map S.homogeneous (i.restrictScalars S.k) P -
      S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).v753664 fun l =>
        aeval (Sum.elim (fun l => i (ξ l)) fun l => j (y l)) (S.G.law j₀ l) :=
    S.G.sound M _ _ _ _ w256073 w845363 j₀ l₀ hjl
  rw [map_neg, sub_neg_eq_add] at w721131
  intro q e hq w681560
  refine (w595768.w184456 S (v294081.w627354 _) w721131 hq).2 ?_
  set G := pull S q ξ j₀
  have w381232 : ∀ p ∈ S.w885065 P, ∀ t : S.E, t ≠ 0 →
      aeval (fun l => algebraMap S.E K ((t • p.1.rep) l)) G = 0 := by
    intro p hp t ht
    have hw : (S.const K p).v753664 fun l => algebraMap S.E K ((t • p.1.rep) l) := by
      have := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) ((v294081.w627354 p).smul ht)
      simp only [IsScalarTower.toAlgHom_apply] at this
      exact this
    have w107972 := w864008 S ((aeval fun l => algebraMap S.E K ((t • p.1.rep) l) :
      MvPolynomial (Fin (S.r + 1)) K →ₐ[K] K).restrictScalars S.E) q ξ j₀
    simp only [AlgHom.restrictScalars_apply, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at w107972
    rw [w107972]
    by_cases hz : ∃ l, aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l) ≠ 0
    · obtain ⟨l, hl⟩ := hz
      have hs := S.G.sound K P (S.const K p) _ _ (v294081.w627354 P) hw j₀ l hl
      have w217862 : P.w440010 S.E (P - S.const K p) := by
        have := w559775 S (neg_mem hp)
        rwa [map_neg, ← sub_eq_add_neg] at this
      exact (w595768.w184456 S (v294081.w627354 _) hs hq).1 (w217862 q e hq w681560)
    · push_neg at hz
      rw [show (fun l => aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l)) = 0 from
        funext hz]
      have h0 := w883088.w465852 hq (0 : K) ξ
      rwa [zero_smul, w681560, mul_zero] at h0
  have hcomp : ∀ β, aeval y (w742773 ((Module.Basis.ofVectorSpace S.E K).coord β) G) = 0 := by
    intro β
    rw [← sum_homogeneousComponent (w742773 _ G), map_sum]
    refine Finset.sum_eq_zero fun d _ => w472162 _ d (homogeneousComponent_isHomogeneous d _) fun p hp => ?_
    refine w595768.w000047 _ _ (fun t ht => ?_) d
    rw [w878239, w381232 p hp t ht, map_zero]
  have hfin := w708855 i j G y hcomp
  have w107972 := w864008 S (((aeval fun l => j (y l)) : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E
    |>.comp (mapAlgHom i)) q ξ j₀
  simp only [AlgHom.comp_apply, mapAlgHom_apply, AlgHom.restrictScalars_apply, map_C, map_X, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_coe] at w107972
  rw [← w107972]
  exact hfin

end w387988.w430892.w578328
