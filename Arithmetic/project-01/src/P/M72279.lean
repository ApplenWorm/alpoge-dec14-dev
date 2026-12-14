import P.M86950
set_option autoImplicit false

namespace w858682.G
open MvPolynomial w955610 E291425
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem w974735 (a : τ → MvPolynomial ι w687479) (h : ∀ j, (a j).IsHomogeneous 1) : ∃ C : ℝ, ∀ z, v818239 (fun j => aeval z (a j)) ≤ v818239 z + C := by
  simpa only [Nat.cast_one, one_mul] using w624930.v156560 a h
theorem w800715 {I : Ideal (MvPolynomial ι w687479)} (hom : Hom I) (e : τ → ι) (nd : ∀ x : ι → w687479, I ≤ w001567 w687479 x → x ∘ e = 0 → x = 0) :
    ∃ C : ℝ, ∀ x : ι → w687479, I ≤ w001567 w687479 x → v818239 x ≤ v818239 (x ∘ e) + C := by
  obtain ⟨t, G, h⟩ := w740347.v035323.v707840 hom (F := fun j => X (e j)) (δ := 1) (fun j => isHomogeneous_X w687479 (e j)) fun x a b =>
    nd x (fun P p => a P p) (funext fun j => by simpa [w740347.v035323.v644959] using congrFun b j)
  obtain ⟨C₁, h₁⟩ := w624930.v156560 (fun p : ι × τ => G p.1 p.2) fun p => (h p.1).2 p.2
  obtain ⟨C₂, h₂⟩ := w974735 (fun i : ι => ∑ j, (X ((i, j), j) : MvPolynomial ((ι × τ) × τ) w687479)) fun i =>
    .sum _ _ _ fun j _ => isHomogeneous_X _ _
  refine ⟨C₁ + C₂, fun x a => ?_⟩
  have b := h₂ fun p => aeval x (G p.1.1 p.1.2) * (x ∘ e) p.2
  have c := w956927 x (t + 1)
  rw [show (fun i => x i ^ (t + 1)) = fun i => ∑ j, aeval x (G i j) * (x ∘ e) j from funext fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, Function.comp_apply] using RingHom.mem_ker.1 (a (h i).1)] at c
  simp only [map_sum, aeval_X] at b
  push_cast at c
  linarith [h₁ x, w624930.v035323.w359426 (fun p : ι × τ => aeval x (G p.1 p.2)) (x ∘ e)]

end w858682.G
