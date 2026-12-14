import P.M10298
set_option autoImplicit false

namespace w249175.P.v419327
open Matrix
variable {ι κ : Type} (δ : Q →+* Q) {x x' y y' z : ι → Q}
theorem w419095 (h : w478944 x y) : w478944 y x := by
  obtain ⟨c, a, e⟩ := h
  exact ⟨c⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem v159054 (h : w478944 x y) (h' : w478944 y z) : w478944 x z := by
  obtain ⟨c, a, e⟩ := h
  obtain ⟨c', a', e'⟩ := h'
  exact ⟨c * c', mul_ne_zero a a', by rw [e, e', smul_smul]⟩
theorem v182749 (h : w478944 x y) : w478944 (δ ∘ x) (δ ∘ y) := by
  obtain ⟨c, a, rfl⟩ := h
  exact ⟨δ c, (_root_.map_ne_zero δ).2 a, funext fun i => δ.map_mul c (y i)⟩
theorem v481252 [Fintype κ] (M : Matrix ι κ Q) (h : ∀ i j, δ (M i j) = M i j) (v : κ → Q) : M *ᵥ (δ ∘ v) = δ ∘ (M *ᵥ v) := funext fun i => by
  show ∑ j, M i j * δ (v j) = δ (∑ j, M i j * v j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [δ.map_mul, h]
theorem w097175 (e : ℕ) (x : ι → Q) : v454453 e (δ ∘ x) = δ ∘ v454453 e x := funext fun w => (_root_.map_prod δ (fun s => x (w s)) Finset.univ).symm
theorem w654577 (x : ι → Q) (y : κ → Q) : w401430 (δ ∘ x) (δ ∘ y) = δ ∘ w401430 x y := funext fun p => (δ.map_mul (x p.1) (y p.2)).symm
theorem v663616 [Fintype ι] (L : w403676 ι) (h : w478944 x x') (h' : w478944 y y') : w478944 (v008408 L x y) (v008408 L x' y') := by
  obtain ⟨c, a, rfl⟩ := h
  obtain ⟨c', a', rfl⟩ := h'
  refine ⟨c * c * (c' * c'), mul_ne_zero (mul_ne_zero a a) (mul_ne_zero a' a'), Eq.trans (congrArg (L *ᵥ ·) (funext fun p => ?_)) (mulVec_smul L _ _)⟩
  simp only [w401430, v454453, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  ring
theorem w482155 (h : w478944 (w401430 x y) (w401430 x' y')) (x0 : x ≠ 0) (w253539 : y ≠ 0) : w478944 x x' := by
  obtain ⟨c, -, e⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w253539
  have q : x = (c * y' j / y j) • x' := funext fun i => by
    have w : x i * y j = c * (x' i * y' j) := congrFun e (i, j)
    show x i = c * y' j / y j * x' i
    rw [div_mul_eq_mul_div, eq_div_iff hj, w]
    ring
  exact ⟨_, fun a => x0 (by rw [q, a, zero_smul]), q⟩
end w249175.P.v419327

open w249175.P.v419327 in
theorem w249175.P.w670872 (w457948 : w249175.v824674) : w249175.w994896 := by
  intro ι T D _ _ _ k R β x ξ τ m γ hγ
  obtain ⟨L₀, G, q, -⟩ := w457948 ι T D k R β x ξ τ m
  obtain ⟨L, hL, w144888⟩ : ∃ L : w249175.w403676 ι, (∀ i j, L i j ∈ k) ∧ w249175.v176951 x L := by
    obtain ⟨c, w292559, hx⟩ := q.exact
    exact ⟨c • L₀, fun i j => k.mul_mem w292559 (q.w824653 i j), m.ext _ hx⟩
  have nz : ∀ (δ : Q →+* Q) a, δ ∘ x a ≠ 0 := fun δ a z => w144888.ne a (funext fun i => (_root_.map_eq_zero δ).1 (congrFun z i))
  have ex : ∀ δ : Q →+* Q, (∀ z ∈ k, δ z = z) → ∀ a, ∃ b, w478944 (δ ∘ x a) (x b) := fun δ h a => (q.cut _ (nz δ a)).1 (by
    rw [w097175, v481252 δ G fun i j => h _ (q.w625833 i j), (q.cut _ (w144888.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩]
    exact funext fun _ => δ.map_zero)
  choose ρ hρ using ex γ.toRingHom hγ
  choose σ hσ using ex γ.symm.toRingHom fun z a => γ.injective ((γ.apply_symm_apply z).trans (hγ z a).symm)
  have l : ∀ a, σ (ρ a) = a := fun a => m.inj _ _ (w249175.P.v419327.v159054 (w419095 (hσ _)) (by
    have := v182749 γ.symm.toRingHom (w419095 (hρ a))
    rwa [show γ.symm.toRingHom ∘ γ.toRingHom ∘ x a = x a from funext fun i => γ.symm_apply_apply _] at this))
  have r : ∀ a, ρ (σ a) = a := fun a => m.inj _ _ (w249175.P.v419327.v159054 (w419095 (hρ _)) (by
    have := v182749 γ.toRingHom (w419095 (hσ a))
    rwa [show γ.toRingHom ∘ γ.symm.toRingHom ∘ x a = x a from funext fun i => γ.apply_symm_apply _] at this))
  have ad : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b => m.inj _ _ (w249175.P.v419327.v159054 (w419095 (hρ _)) (w482155 (y' := x (ρ a - ρ b)) (by
    have := v663616 L (hρ a) (hρ b)
    rw [v008408, w097175, w097175, w654577, v481252 γ.toRingHom L fun i j => hγ _ (hL i j)] at this
    rw [w654577]
    exact w249175.P.v419327.v159054 (w419095 (v182749 _ (w144888.add a b))) (w249175.P.v419327.v159054 this (w144888.add _ _))) (nz γ.toRingHom (a + b)) (nz γ.toRingHom (a - b))))
  exact ⟨⟨⟨ρ, σ, l, r⟩, ad⟩, fun a => w419095 (hρ a)⟩
