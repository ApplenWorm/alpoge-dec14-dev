import Mathlib
set_option autoImplicit false

namespace w341306.w776185.w991922
open MvPolynomial
variable {S R ι : Type} [AddCommGroup S] [Module ℂ S] [CommRing R] [Fintype ι] [DecidableEq ι]

theorem v791119 {E : Type} [Ring E] {a y D δ : E} (h1 : D * a + a * D = 0) (h2 : D * y + y * D = -δ) (h3 : a * δ = δ * a) (h4 : a * a = 0) :
    (a * δ + D) * (1 - a * y) = (1 - a * y) * D := by
  have : (a * δ + D) * (1 - a * y) = (1 - a * y) * D + a * δ - a * (δ * a) * y - (D * a + a * D) * y + a * (D * y + y * D) := by noncomm_ring
  rw [this, h1, h2, ← h3, ← mul_assoc, h4]
  noncomm_ring

theorem v537254 (ρ : R →+* Module.End ℂ S) (a b b' : ι → Module.End ℂ S) (w032096 : ∀ i r, Commute (a i) (ρ r)) (w246440 : ∀ i r, Commute (b i) (ρ r)) (w156478 : ∀ i r, Commute (b' i) (ρ r))
    (w141433 : ∀ i j, a i * a j + a j * a i = 0) (w925231 : ∀ i j, b i * a j + a j * b i = 0) (w085426 : ∀ i j, a i * b' j + b' j * a i = 0)
    (w128421 : ∀ i j, b i * b' j + b' j * b i = if i = j then 1 else 0) (P f : ι → R) (Φ : ι → ι → R) (x : R) (l : S →ₗ[ℂ] ℂ) (la : ∀ i u, l (a i u) = 0)
    (q : S) (hq : ∀ i, b i q = 0 ∧ ρ (f i) q = 0) :
    ∃ u, (∑ i, a i * ρ (f i + ∑ j, P j * Φ i j) - ∑ j, b j * ρ (P j) : Module.End ℂ S) u = 0 ∧ l (ρ x u) = l (ρ x q) := by
  let ac : Module.End ℂ S →+ Module.End ℂ S →+ Module.End ℂ S := AddMonoidHom.mul + AddMonoidHom.mul.flip
  have key : ∀ {X Y : Module.End ℂ S}, (∀ r, Commute X (ρ r)) → (∀ r, Commute Y (ρ r)) → ∀ r s, ac (X * ρ r) (Y * ρ s) = (X * Y + Y * X) * ρ (r * s) := fun {X Y} hX hY r s => by
    show X * ρ r * (Y * ρ s) + Y * ρ s * (X * ρ r) = _
    rw [(hY r).symm.mul_mul_mul_comm, (hX s).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, mul_comm s, add_mul]
  have a2 : ∀ i, a i * a i = 0 := fun i => (smul_eq_zero.1 ((two_smul ℂ _).trans (w141433 i i))).resolve_left two_ne_zero
  have : ∀ s : Finset ι, ∃ u, (∑ i ∈ s, a i * ρ (∑ j, P j * Φ i j) - ∑ j, b j * ρ (P j) : Module.End ℂ S) u = 0 ∧ (∀ i, ρ (f i) u = 0) ∧ l (ρ x u) = l (ρ x q) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨q, by simp [(w246440 _ _).eq, (hq _).1], fun i => (hq i).2, rfl⟩
    | cons k s hk ih =>
      obtain ⟨u, h1, h2, h3⟩ := ih
      have c : ∀ r, Commute (ρ r) (1 - a k * ∑ j, b' j * ρ (Φ k j)) := fun r => (Commute.one_right _).sub_right ((w032096 k r).symm.mul_right
        (Commute.sum_right _ _ _ fun j _ => (w156478 j r).symm.mul_right ((Commute.all _ _).map ρ)))
      refine ⟨(1 - a k * ∑ j, b' j * ρ (Φ k j) : Module.End ℂ S) u, ?_, fun i => ?_, ?_⟩
      · rw [Finset.sum_cons, add_sub_assoc, ← Module.End.mul_apply, v791119 ?_ ?_ (w032096 k _).eq (a2 k), Module.End.mul_apply, h1, map_zero]
        · show ac _ _ = _
          rw [← mul_one (a k), ← map_one ρ, map_sub, map_sum ac, map_sum ac]
          simp only [AddMonoidHom.sub_apply, AddMonoidHom.finsetSum_apply, key (w032096 _) (w032096 _), key (w246440 _) (w032096 _), w141433, w925231, zero_mul, Finset.sum_const_zero, sub_zero]
        · show ac _ _ = _
          rw [map_sum (ac _), map_sub, map_sum ac, map_sum ac]
          simp only [AddMonoidHom.sub_apply, AddMonoidHom.finsetSum_apply, key (w032096 _) (w156478 _), key (w246440 _) (w156478 _), w085426, w128421, zero_mul, Finset.sum_const_zero, zero_sub,
            ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
          rw [map_sum]
      · rw [← Module.End.mul_apply, (c _).eq, Module.End.mul_apply, h2, map_zero]
      · rw [← Module.End.mul_apply, (c _).eq, Module.End.mul_apply, LinearMap.sub_apply, map_sub, Module.End.mul_apply, la, sub_zero]
        exact h3
  obtain ⟨u, h1, h2, h3⟩ := this Finset.univ
  refine ⟨u, ?_, h3⟩
  simp only [map_add, mul_add, Finset.sum_add_distrib, add_sub_assoc, LinearMap.add_apply, h1]
  simp [h2]

theorem w301269 (g : MvPolynomial ι ℂ) : ∃ Φ : ι → MvPolynomial (ι ⊕ ι) ℂ,
    aeval (fun i => X (.inl i) + (2 : ℂ) • X (.inr i) : ι → MvPolynomial (ι ⊕ ι) ℂ) g = rename .inl g + ∑ j, X (.inr j) * Φ j := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p q hp hq => exact hp.elim fun Φ e => hq.elim fun Ψ e' => ⟨Φ + Ψ, by simp only [map_add, e, e', Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring⟩
  | mul_X p i hp =>
    obtain ⟨Φ, e⟩ := hp
    refine ⟨fun j => Φ j * (X (.inl i) + (2 : ℂ) • X (.inr i)) + if j = i then (2 : ℂ) • rename .inl p else 0, ?_⟩
    rw [map_mul, e]
    simp only [map_mul, aeval_X, rename_X, mul_add (X _), Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, two_smul]
    ring

theorem w199804 {σ E : Type} [Ring E] [Algebra ℂ E] (ρ : MvPolynomial σ ℂ →ₐ[ℂ] E) {e : E} (h : ∀ i, Commute e (ρ (X i))) (g : MvPolynomial σ ℂ) : Commute e (ρ g) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact (ρ.commutes c).symm ▸ (Algebra.commutes c e).symm
  | add p q hp hq => exact map_add ρ p q ▸ hp.add_right hq
  | mul_X p i hp => exact map_mul ρ p _ ▸ hp.mul_right (h i)
end w341306.w776185.w991922
