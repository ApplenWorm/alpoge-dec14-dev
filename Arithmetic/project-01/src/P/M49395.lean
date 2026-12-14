import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M91404
import P.M20229
import P.M40906
import P.M16361

namespace w357067.w409063

open w309431 w309431.B.G
open w217432 v790910 Filter Topology Matrix CategoryTheory AlgebraicGeometry
open w353565 (w867079)
variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type} [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ w300491 A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : w300491 A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem w754545 {x y : ι → ℂ} (h : w867079 x y) (i j : ι) : x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem w427564 {x y : ι → ℂ} (h : w867079 x y) (j : ι) : x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem w901739 (k : w236420 t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : w536585.v200799 π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : w300491 A σ, ⊤ ≤ Q.v207258 ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r => ev Q.v207258 V (t r)) P = 0 := by
  classical
  have w293545 : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have w309973 : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp w293545) i
  have w464246 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    w242173.K.w605986 isOpen_univ (w309973 i).differentiableOn a trivial
  obtain ⟨C, hC, w443008⟩ := w308173 s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).v207258 V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).v207258 V (t r)) P = 0 := fun p => by
    refine w038768 (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact w707843 (w464246 p.1) (w464246 p.2)
      | some r => exact w823605 k (t r)
    · obtain ⟨y, hy, m⟩ := w443008 z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, w754545 b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, w754545 b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none => exact (w464246 i z).continuousAt.div (w464246 j z).continuousAt ((w427564 b j).1 n)
  | some r => exact ((k.w499379 V (t r)).2.differentiableAt ((k.w499379 V (t r)).1.mem_nhds hQ)).continuousAt

theorem w012986 (k : w236420 t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : w536585.v200799 π f)
    (e' : w536585.v200799 π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ} (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → w867079 (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, w300491.map A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := w901739 k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ := w300319 e' (m.comp (κ.comp ((w300491.map A _ c').comp u)))
    (τ := fun z r => ev (u z).v207258 V (t r)) (analyticAt_pi_iff.2 fun j =>
      w242173.K.w605986 (k.w499379 V (t j)).1 (k.w499379 V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.w499379 V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := w505485.w888505 hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.w069986 (κ (w300491.map A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (w427564 p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (w300491.map A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (w754545 p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : w300491.map A _ c' (u x) = Q := by
    rw [← hx, w462507 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply w300491.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.v207258 = _
    simp
  rw [← this]
  rfl

end w357067.w409063
