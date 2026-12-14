import P.M72959
import P.M39144

namespace v790910.w505485

open w217432 Filter Topology CategoryTheory AlgebraicGeometry w412742 w041941 MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem w981535 {F : Type} [Field F] {n : ℕ} {A : w589644 F} (C : w862183 A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ w300491 A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).v207258 ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).v207258 ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).v207258 W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, w430807⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = v159054 o ≫ C.θ := by rw [w430807, w315498, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := w753420 (n := n) o
  have w277002 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have w747348 : e₀.symm 0 = o := by rw [← w277002, e₀.left_inv a1]
  obtain ⟨e, e1, e2, w694113⟩ : ∃ e : OpenPartialHomeomorph (w232236 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (v159054 w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = v159054 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (w591056 C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (w591056 C.θ), fun _ => rfl⟩
  have w464246 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : w232236 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      v159054 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (v159054 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z w512847 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := v807956 C.θ h (congrArg w384715 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((w512847 (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((w512847 f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
    filter_upwards [(w512847 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : w449565 e := ⟨e1, by rw [ho, e2, w277002], by
    simp only [w694113, w029203]
    refine w464246 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← w029203, Prod.fst_zero, Prod.snd_zero, w747348, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := v600148 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := w041941.v044035 A
  obtain ⟨u, u1, w780697, w991243, ⟨k, w456038, w475049, w303567⟩, -⟩ := w041149 hc hd
  have w614456 : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [w475049]; exact (a3 a).differentiableAt)
      w303567.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ w384715 (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ w384715 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (w384715 (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := w134673 (u z).toMul
    have w501216 : ∀ᶠ x in 𝓝 0, w384715 (u (z + x)).toMul = v657442 (productMap w (e₀.symm (k x))).toRingHom ≫
        w384715 ((v159054 includeLeft ≫ κ) * (v159054 includeRight ≫ C.θ)) := w456038.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, w694113, w029203]; rfl
    obtain ⟨w087246, w105579⟩ := w528248 (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (w614456 b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← w501216.self_of_nhds, add_zero]; exact hz) s
    have w317680 : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(w317680.eventually (w501216.and w087246)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ w105579)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((w317680.eventually w501216).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, w780697, w991243, key⟩

end v790910.w505485
