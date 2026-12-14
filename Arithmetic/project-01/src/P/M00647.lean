module
public import P.M50270
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial TensorProduct v100749

section Transport

variable {C R R' M M' F : Type*} [LinearOrder C] [CommRing R] [CommRing R'] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R' M'] [FunLike F M M'] [AddMonoidHomClass F M M']

omit [AddMonoidHomClass F M M'] in
private lemma w218273 (g : F) {f : Module.End R M} {f' : Module.End R' M'}
    (h : ∀ z, g (f z) = f' (g z)) (n : ℕ) (z : M) : g ((f ^ n) z) = (f' ^ n) (g z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

omit [AddMonoidHomClass F M M'] in
private lemma w909493 (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (I : Finset C) (z : M) :
    g (w540970 y I z) = w540970 y' I (g z) := by
  unfold w540970
  induction I.sort (· ≤ ·) generalizing z with
  | nil => simp
  | cons c l ih => simp [Module.End.mul_apply, h, ih]

private lemma w717798 (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (N : ℕ) (c : Finset C → M) (J : Finset C) :
    g (w587209 y N c J) = w587209 y' N (fun I => g (c I)) J := by
  simp [w587209, w218273 g (h _)]

private theorem w698709 (y : C → Module.End R M) (ℳ : ℕ → Submodule R M)
    (y' : C → Module.End R' M') (ℳ' : ℕ → Submodule R' M') (e : M ≃+ M')
    (hy : ∀ c z, e (y c z) = y' c (e z)) (w348815 : ∀ d z, z ∈ ℳ d ↔ e z ∈ ℳ' d) (q m : ℕ)
    (h : w712523 y ℳ q m) : w712523 y' ℳ' q m := by
  intro N c hc hcyc
  obtain ⟨N', b, hb, hcb⟩ := h N (fun I => e.symm (c I))
    (fun I hI => (w348815 _ _).2 (by simpa using hc I hI)) fun J w513829 => by
      obtain ⟨N', hN'⟩ := hcyc J w513829
      refine ⟨N', e.injective ?_⟩
      rw [w218273 e (w909493 e hy J), w717798 e hy, map_zero]
      simpa using hN'
  refine ⟨N', fun I => e (b I), fun I hI => (w348815 _ _).1 (hb I hI), fun I hI => ?_⟩
  have := congrArg e (hcb I hI)
  rw [w218273 e (w909493 e hy I), w717798 e hy] at this
  simpa using this

end Transport

section BaseChange

variable {ι B T : Type} [CommRing B] [CommRing T] [Algebra B T] (𝔞 : Ideal (MvPolynomial ι B))

private def w996682 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] T ≃+*
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B T _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ T).toRingEquiv.trans
        (algebraTensorAlgEquiv B T).toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma w571059 (p : MvPolynomial ι B) (b : T) :
    w996682 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B T) p) := by
  simp [w996682]

private def w730240 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (Unit →₀ T) ≃+
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (LinearEquiv.lTensor _ (Finsupp.uniqueLinearEquiv B T ())).toAddEquiv.trans
    (w996682 𝔞).toAddEquiv

private lemma w585615 (p : MvPolynomial ι B) (f : Unit →₀ T) :
    w730240 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) =
      Ideal.Quotient.mk _ (f () • MvPolynomial.map (algebraMap B T) p) := by
  simp [w730240, w571059]

private lemma w087150 (c : ι) (z) :
    w730240 𝔞 (w266051 𝔞 (Unit →₀ T) c z) =
      Ideal.Quotient.mk _ (X c) * w730240 𝔞 z := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [w266051, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
    rw [← map_mul, w585615, w585615,
      map_mul (MvPolynomial.map _), map_X, ← mul_smul_comm, map_mul (Ideal.Quotient.mk _)]
  | add z w hz hw => simp_all [mul_add]

private lemma w416155 (d : ℕ) (z) :
    z ∈ w058857 𝔞 (Unit →₀ T) d ↔ w730240 𝔞 z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ T (𝔞.map (MvPolynomial.map (algebraMap B T)))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι T d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B T)
      refine ⟨⟨f () • MvPolynomial.map (algebraMap B T) s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [w585615]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · rintro ⟨⟨s, hs⟩, w671154⟩
    have hz : z = (w730240 𝔞).symm (Ideal.Quotient.mk _ s) := by
      rw [AddEquiv.eq_symm_apply, ← w671154]
      rfl
    have hmono : ∀ (μ : ι →₀ ℕ) (b : T), μ.degree = d →
        (w730240 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) ∈
          w058857 𝔞 (Unit →₀ T) d := by
      intro μ b hμ
      have : (w730240 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single () b := by
        rw [AddEquiv.symm_apply_eq, w585615]
        simp [smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single () b, by simp⟩
    rw [hz, s.as_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

end BaseChange

theorem w190844 : w091295 := by
  intro B T ι _ _ _ _ 𝔞 q m h
  exact w698709 _ _ _ _ (w730240 𝔞)
    (w087150 𝔞) (w416155 𝔞) q m h

end w439130.w611278.w141474
