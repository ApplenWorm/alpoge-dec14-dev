import P.M84887
import P.M92043
import P.M84806

namespace w595962.v240081.v687229

open w242173.K Matrix

open private w439219 from P.M84887
open private w756788 from P.M92043

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem w459797 (X : w544855 g k Γ) {q : ℕ} {F : V (Fin g) → ℂ}
    (h : w463289 X.Ω X.lattice q F) : w595962.w884518 k X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  have mem : ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) ∈ w123946.w829584 (Fin g) := by
    simp only [w123946.w829584, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun i => ⟨l.1 i, by simp⟩, fun i => ⟨l.2 i, by simp⟩⟩
  convert h.2 _ (X.exponent _ mem) using 2
  ext i <;> simp [w123946.v382633, w502884]

private theorem w418991 {Ω : Matrix (Fin g) (Fin g) ℂ} {N M : ℕ} (w976298 : w421579 Ω) (hN : Even N)
    (b : w529675 (Fin g) N) : w595962.w884518 M Ω (N ^ 2) fun a => v821038 N Ω a b := by
  refine ⟨⟨fun z => w619250 N Ω z b, differentiable_pi.1 (w756788 w976298 N) b, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · beta_reduce
    rw [congrFun (w976298.w176660 N a) b, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · have e1 : (M : ℝ) • w502884 l = w502884 ((M : ℤ) • l) := by
      ext i <;> simp [w502884]
    rw [v159054, e1, congrFun (w976298.w520184 hN a _) b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← w561525.w958366,
      w672494]
    push_cast
    rw [show ((N : ℂ) ^ 2 * -(sym a (w502884 ((M : ℤ) • l)) : ℂ) + (N : ℂ) ^ 2 * (sym a (w502884 ((M : ℤ) • l)) : ℂ)) = 0 by
      ring, w561525.w287139, one_mul]

theorem w242772 {Ω : Matrix (Fin g) (Fin g) ℂ} {ι : Type} [Fintype ι] {N M : ℕ} (w976298 : w421579 Ω) (hN : Even N)
    (N₀ : N ≠ 0) (M₀ : M ≠ 0) {P : ι → V (Fin g) → ℂ} (hP : ∀ l, w595962.w884518 M Ω (N ^ 2) (P l)) :
    ∃ φ : (Fin g → ℂ) → ι ⊕ w529675 (Fin g) N → ℂ, Cone Set.univ φ ∧
      ∀ a, ∃ e : ℂ, e ≠ 0 ∧ ∀ l, P l a = e * φ (w443008 Ω a) (.inl l) := by
  obtain ⟨R, hR⟩ := w976298.w867373
  have E := w037338 w976298 hN N₀
  choose f hf e using fun l => (hP l).w499379
  let φ : (Fin g → ℂ) → ι ⊕ w529675 (Fin g) N → ℂ := fun z => Sum.elim (f · z) (w619250 N Ω z)
  have fac (l a) : P l a = ex ((N : ℂ) ^ 2 * (w040329 a.1 ⬝ᵥ w443008 Ω a)) * φ (w443008 Ω a) (.inl l) := by
    rw [e]
    push_cast
    rfl
  let ψ : ι ⊕ w529675 (Fin g) N → V (Fin g) → ℂ := fun j a => Sum.elim (P · a) (v821038 N Ω a) j
  have value (a) : (ψ · a) = ex ((N : ℂ) ^ 2 * (w040329 a.1 ⬝ᵥ w443008 Ω a)) • φ (R a) := funext fun j => by
    rw [hR]
    cases j with
    | inl l => exact fac l a
    | inr b => exact congrFun (w976298.w176660 N a) b
  have w128438 : Differentiable ℂ φ := differentiable_pi.2 fun j => by
    cases j with
    | inl l => exact hf l
    | inr b => exact differentiable_pi.1 E.differentiable b
  let W : (ι ⊕ w529675 (Fin g) N → ℂ) →L[ℂ] (w529675 (Fin g) N → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : w619250 N Ω = W ∘ φ := rfl
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, φ z = c • φ w := by
    have hψ (j) : w595962.w884518 M Ω (N ^ 2) (ψ j) := by
      cases j with
      | inl l => exact hP l
      | inr b => exact w418991 w976298 hN b
    obtain ⟨C, hC, cover⟩ := w439219 w976298 E M₀ hψ
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (w561525.w714227 _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  refine ⟨φ, ⟨isOpen_univ, isPreconnected_univ, w605986 isOpen_univ w128438.differentiableOn,
    fun z _ o => E.ne_zero z (by rw [comp, Function.comp_apply, o, map_zero]), compact,
    fun z _ t c ht => E.w808836 z t c (by
      rw [comp, (W.hasFDerivAt.comp z (w128438 z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩, fun a => ⟨_, w561525.w714227 _, fun l => fac l a⟩⟩

end w595962.v240081.v687229
