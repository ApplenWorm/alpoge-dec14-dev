import P.M37478

set_option autoImplicit false
noncomputable section
namespace w581521.w406886
open MvPolynomial

theorem w145791 {κ : Type} {P : MvPolynomial κ ℂ} {w : ℕ} (h : P.IsHomogeneous w) (a : ℂ) (x : κ → ℂ) :
    eval (a • x) P = a ^ w * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = w := by
    have := h (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem w597172 {A B κ κ' : Type} [Fintype κ] (X : Set A) (Y : Set B) (θ : A → κ → ℂ) (θ' : B → κ' → ℂ) (F : A → B → ℂ) (w w' : ℕ)
    (h1 : ∀ q ∈ Y, ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous w ∧ ∀ p ∈ X, F p q = eval (θ p) P)
    (h2 : ∀ p ∈ X, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous w' ∧ ∀ q ∈ Y, F p q = eval (θ' q) Q) :
    ∃ (N : ℕ) (P : Fin N → MvPolynomial κ ℂ) (Q : Fin N → MvPolynomial κ' ℂ),
      (∀ i, (P i).IsHomogeneous w ∧ (Q i).IsHomogeneous w') ∧
      ∀ p ∈ X, ∀ q ∈ Y, F p q = ∑ i, eval (θ p) (P i) * eval (θ' q) (Q i) := by
  let ev : MvPolynomial κ ℂ →ₗ[ℂ] X → ℂ := LinearMap.pi fun p => (aeval (θ p)).toLinearMap
  have he : ∀ P (p : X), ev P p = eval (θ p) P := fun P p => RingHom.congr_fun (coe_aeval_eq_eval (θ p)) P
  let V := (homogeneousSubmodule κ ℂ w).map ev
  have le : homogeneousSubmodule κ ℂ w ≤ restrictTotalDegree κ ℂ w := fun P h =>
    (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le h)
  haveI : Module.Finite ℂ (homogeneousSubmodule κ ℂ w) := Submodule.finiteDimensional_of_le le
  haveI : Module.Finite ℂ V := Module.Finite.map _ _
  have mem : ∀ q ∈ Y, (fun p : X => F p q) ∈ V := fun q hq =>
    let ⟨P, a, b⟩ := h1 q hq; ⟨P, a, funext fun p => (he P p).trans (b p p.2).symm⟩
  have sp : ∀ c : V →ₗ[ℂ] ℂ, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous w' ∧ ∀ q (hq : q ∈ Y), c ⟨_, mem q hq⟩ = eval (θ' q) Q := by
    intro c
    have t : Submodule.span ℂ (Set.range fun p : X => (LinearMap.proj p : (X → ℂ) →ₗ[ℂ] ℂ).comp V.subtype) = ⊤ :=
      Submodule.span_eq_top_of_ne_zero fun z hz => by
        obtain ⟨p, hp⟩ := Function.ne_iff.1 (show z.1 ≠ 0 from fun e => hz (Subtype.ext e))
        exact ⟨_, ⟨p, rfl⟩, hp⟩
    have m := t.ge (Submodule.mem_top (x := c))
    induction m using Submodule.span_induction with
    | mem c h =>
      obtain ⟨p, rfl⟩ := h
      exact h2 p p.2
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, fun _ _ => (map_zero _).symm⟩
    | add c c' _ _ a a' =>
      obtain ⟨Q, a, b⟩ := a
      obtain ⟨Q', a', b'⟩ := a'
      exact ⟨Q + Q', a.add a', fun q hq => by rw [LinearMap.add_apply, b q hq, b' q hq, map_add]⟩
    | smul s c _ a =>
      obtain ⟨Q, a, b⟩ := a
      exact ⟨s • Q, (homogeneousSubmodule κ' ℂ w').smul_mem s a, fun q hq => by rw [LinearMap.smul_apply, b q hq, smul_eval, smul_eq_mul]⟩
  let b := Module.finBasis ℂ V
  choose Q hQ w137746 using fun i => sp (b.coord i)
  choose P hP w188036 using fun i => Submodule.mem_map.1 (b i).2
  refine ⟨_, P, Q, fun i => ⟨hP i, hQ i⟩, fun p hp q hq => ?_⟩
  have := congrArg (fun v : V => v.1 ⟨p, hp⟩) (b.sum_repr ⟨_, mem q hq⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← w137746 i q hq, ← w188036 i, he, mul_comm]; rfl

end w581521.w406886
