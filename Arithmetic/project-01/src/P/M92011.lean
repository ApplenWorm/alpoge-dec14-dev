import Mathlib

noncomputable section
open Filter Topology Matrix Set

namespace w675311.w776185.w441309
variable {n N : ℕ} {pj : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (hp : ∀ x i j, pj x i j = x i * star (x j) / (star x ⬝ᵥ x)) (l : Fin N → ℂ)

def w225675 (q : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℂ := (star l ⬝ᵥ q *ᵥ l)⁻¹ • q *ᵥ l

theorem nz {z : Fin N → ℂ} (h : z ≠ 0) : star z ⬝ᵥ z ≠ 0 := by
  open scoped ComplexOrder in exact mt dotProduct_star_self_eq_zero.1 h
theorem w738649 : ContinuousOn (w225675 l) {q | star l ⬝ᵥ q *ᵥ l ≠ 0} :=
  ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).continuousOn.inv₀ fun _ h => h).smul
    (continuous_id.matrix_mulVec continuous_const).continuousOn
theorem hom {G : MvPolynomial (Fin N) ℂ} {d : ℕ} (h : G.IsHomogeneous d) (c : ℂ) {z : Fin N → ℂ} (e : MvPolynomial.eval z G = 0) :
    MvPolynomial.eval (c • z) G = 0 := by
  rw [← mul_zero (c ^ d), ← e, MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : ∑ i ∈ m.support, m i = d := by
    by_contra n
    exact MvPolynomial.mem_support_iff.1 hm (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem w729444 {p : (Fin n → ℂ) → Fin N → ℂ} {y : Fin n → ℂ} (L : (Fin N → ℂ) →L[ℂ] Fin n → ℂ) (a : AnalyticAt ℂ p y)
    (h : ∀ᶠ z in 𝓝 y, star l ⬝ᵥ p z = 1 ∧ L (p z) = z) (c : ℂ) (w : Fin n → ℂ) (e : c • p y + fderiv ℂ p y w = 0) : c = 0 ∧ w = 0 := by
  have d := a.differentiableAt.hasFDerivAt
  let Λ : (Fin N → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ⟨⟨(star l ⬝ᵥ ·), dotProduct_add _⟩, fun c x => dotProduct_smul c _ x⟩
  have e1 := (Λ.hasFDerivAt.comp y d).unique ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (h.mono fun _ q => q.1))
  have e2 := (L.hasFDerivAt.comp y d).unique ((hasFDerivAt_id y).congr_of_eventuallyEq (h.mono fun _ q => q.2))
  have w694113 : Λ (fderiv ℂ p y w) = 0 := DFunLike.congr_fun e1 w
  have w033666 : L (fderiv ℂ p y w) = w := DFunLike.congr_fun e2 w
  have w574061 : Λ (p y) = 1 := h.self_of_nhds.1
  have c0 : c = 0 := by simpa [w694113, w574061] using congrArg Λ e
  rw [c0, zero_smul, zero_add] at e
  exact ⟨c0, by rw [← w033666, e, map_zero]⟩

include hp
theorem v481252 (z : Fin N → ℂ) : pj z *ᵥ l = (star z ⬝ᵥ l / (star z ⬝ᵥ z)) • z := by
  funext i
  simp only [mulVec, hp, Pi.smul_apply, smul_eq_mul]
  generalize star z ⬝ᵥ z = s
  simp only [dotProduct, Finset.sum_div, Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem w942729 {z : Fin N → ℂ} (h : z ≠ 0) {c : ℂ} (c0 : c ≠ 0) : pj (c • z) = pj z := by
  ext i j
  have := nz h
  have : star c ≠ 0 := star_ne_zero.2 c0
  simp only [hp, star_smul, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul, star_mul]
  field_simp
theorem w132353 : ContinuousOn pj {z | z ≠ 0} := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
  simp only [hp]
  exact ContinuousOn.div (by fun_prop) (continuous_star.dotProduct continuous_id).continuousOn fun _ h => nz h
theorem v122109 {z : Fin N → ℂ} (h : z ≠ 0) (e : star l ⬝ᵥ z = 1) : star l ⬝ᵥ pj z *ᵥ l ≠ 0 ∧ w225675 l (pj z) = z := by
  have e' : star z ⬝ᵥ l = 1 := by rw [star_dotProduct, e, star_one]
  have s : (1 : ℂ) / (star z ⬝ᵥ z) ≠ 0 := one_div_ne_zero (nz h)
  rw [w225675, v481252 hp, dotProduct_smul, e, e', smul_eq_mul, mul_one, inv_smul_smul₀ s]
  exact ⟨s, rfl⟩

theorem w667821 {C Ω : Set (Fin N → ℂ)} {D : Set (Fin n → ℂ)} (w813080 : IsOpen Ω) (w647082 : IsOpen D) (ne : D.Nonempty) (L : (Fin N → ℂ) →L[ℂ] Fin n → ℂ)
    {p : (Fin n → ℂ) → Fin N → ℂ} (cp : ContinuousOn p D) (hC : ∀ z ∈ C, z ≠ 0 ∧ ∀ c ≠ (0 : ℂ), c • z ∈ C)
    (mem : ∀ y ∈ D, p y ∈ C ∩ Ω ∧ star l ⬝ᵥ p y = 1 ∧ L (p y) = y) (w069986 : ∀ z ∈ C ∩ Ω, star l ⬝ᵥ z = 1 → L z ∈ D ∧ p (L z) = z)
    {M : Type} [TopologicalSpace M] {ε : M → Matrix (Fin N) (Fin N) ℂ} (em : IsEmbedding ε) (w510753 : range ε = pj '' C) :
    ∃ c : OpenPartialHomeomorph M (Fin n → ℂ), c.target = D ∧ c.source = ε ⁻¹' ({q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ w225675 l ⁻¹' Ω) ∧
      (∀ x, c x = L (w225675 l (ε x))) ∧ ∀ y ∈ D, pj (p y) = ε (c.symm y) := by
  have r : ∀ y ∈ D, pj (p y) ∈ range ε := fun y m => w510753 ▸ mem_image_of_mem _ (mem y m).1.1
  have : Nonempty M := let ⟨y, m⟩ := ne; let ⟨x, _⟩ := r y m; ⟨x⟩
  have w136914 : ∀ y ∈ D, ε (Function.invFun ε (pj (p y))) = pj (p y) := fun y m => Function.invFun_eq (r y m)
  have o := fun y m => v122109 hp l (hC _ (mem y m).1.1).1 (mem y m).2.1
  have key : ∀ x, ε x ∈ {q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ w225675 l ⁻¹' Ω → L (w225675 l (ε x)) ∈ D ∧ pj (p (L (w225675 l (ε x)))) = ε x := fun x m => by
    obtain ⟨z, zc, e⟩ : ε x ∈ pj '' C := w510753 ▸ mem_range_self x
    have u : star l ⬝ᵥ w225675 l (ε x) = 1 := by rw [w225675, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ m.1]
    obtain ⟨c, w382967⟩ : ∃ c : ℂ, w225675 l (ε x) = c • z := ⟨_, by rw [← e, w225675, v481252 hp l z, smul_smul]⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      simp [w382967] at u
    obtain ⟨a, b⟩ := w069986 _ ⟨w382967 ▸ (hC z zc).2 c c0, m.2⟩ u
    exact ⟨a, by rw [b, w382967, w942729 hp (hC z zc).1 c0, e]⟩
  have w657810 : IsOpen ({q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ w225675 l ⁻¹' Ω) := (w738649 l).isOpen_inter_preimage
    (isOpen_ne_fun (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)) continuous_const) w813080
  refine ⟨{ toFun := fun x => L (w225675 l (ε x))
            invFun := fun y => Function.invFun ε (pj (p y))
            source := ε ⁻¹' ({q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ w225675 l ⁻¹' Ω)
            target := D
            map_source' := fun x m => (key x m).1
            map_target' := fun y m => ?_
            left_inv' := fun x m => em.injective ((w136914 _ (key x m).1).trans (key x m).2)
            right_inv' := fun y m => ?_
            open_source := w657810.preimage em.continuous
            open_target := w647082
            continuousOn_toFun := L.continuous.comp_continuousOn ((w738649 l).comp em.continuous.continuousOn fun x m => m.1)
            continuousOn_invFun := em.continuousOn_iff.2 (((w132353 hp).comp cp fun y m => (hC _ (mem y m).1.1).1).congr w136914) },
    rfl, rfl, fun _ => rfl, fun y m => (w136914 y m).symm⟩
  · rw [mem_preimage, w136914 y m]
    exact ⟨(o y m).1, by rw [mem_preimage, (o y m).2]; exact (mem y m).1.2⟩
  · rw [w136914 y m, (o y m).2, (mem y m).2.2]
omit hp in
theorem w955998 {Ω : Set (Fin N → ℂ)} (w813080 : IsOpen Ω) : IsOpen ({q | star l ⬝ᵥ q *ᵥ l ≠ 0} ∩ w225675 l ⁻¹' Ω) := (w738649 l).isOpen_inter_preimage
  (isOpen_ne_fun (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)) continuous_const) w813080

end w675311.w776185.w441309
