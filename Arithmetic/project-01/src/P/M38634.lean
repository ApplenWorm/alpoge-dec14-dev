import P.M39739
import P.M23399
import P.M93986
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open MvPolynomial (eval)
open w341306
namespace w675311.w776185.w621919
variable {n N d : ℕ} {J : Type} {G ξ : J → w704041 N}

theorem w831843 (cl : w889430) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {x η η' : E N} {a : ℂ} (a0 : a ≠ 0)
    (q : w698218 G ξ x η) (q' : w698218 G ξ (a • x) η') : ∃ b : ℂ, η' = a • η + b • x := by
  have t := w502780.v833398 h h' a0 q.2.1 q'.2.1
  obtain ⟨u, hu⟩ : ∃ u, u = a⁻¹ • η' - η := ⟨_, rfl⟩
  rw [← hu] at t
  have t' : w327731 G x (a • u) = 0 := funext fun j => by
    refine Eq.trans ?_ ((congrArg (a * ·) (congrFun t j)).trans (mul_zero a))
    simp only [w327731, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  have f := q'.2.2 _ (((((cl N J G x).2.2.2.2 d h q.1).2 a a0).2 _).2 t')
  have e := w214124.v308409 a0 q.1.1 (a⁻¹ • η') u 0 0
  rw [zero_smul, add_zero, add_zero, smul_inv_smul₀ a0, f] at e
  have z : w815918 x u u = 0 := (congrArg (w214124.w387038 x x u) hu).trans ((map_sub _ _ _).trans (sub_eq_zero.2 (e.symm.trans (q.2.2 u t).symm)))
  obtain ⟨c, hc⟩ := not_forall.1 fun w => (w214124.v585129 q.1.1 w).ne' z
  rw [not_not, hu] at hc
  refine ⟨-(a * c), ?_⟩
  rw [← smul_inv_smul₀ a0 η', eq_add_of_sub_eq (eq_neg_of_add_eq_zero_right hc), smul_add, smul_neg, smul_smul, neg_smul, add_comm]

theorem v224196 (o : w042025) {X : w990568 n} {ε : X.M → w427199 N} {c c' : w289150 n X.M} {p p' : E n → E N} {z : X.M} (hc : w660551 c) (hc' : w660551 c')
    (q : w478944 G ε c p z) (q' : w478944 G ε c' p' z) {s s' a b : ℂ} {D D' : E N} (s0 : s ≠ 0) (w906271 : s' ≠ 0)
    (e : s' • p' (c' z) = a • s • p (c z)) (e' : D' = a • D + b • s • p (c z)) :
    w255332 c' (c' z) (toP c (c z) (w142141 p (fun _ => s⁻¹ • D) (c z))) = w142141 p' (fun _ => s'⁻¹ • D') (c' z) := by
  obtain ⟨a1, -, a3, w560602, -⟩ := o.D1 n X
  obtain ⟨-, t, r, r1, r2⟩ := (o.w778853 n N 0 J _ G ε c c' p p' z).2 ((o.w778853 n N 0 J _ G ε c c p p z).1 q).1 ((o.w778853 n N 0 J _ G ε c' c p' p z).1 q').1
  have k : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv q.1)
  have i := q.2.self_of_nhds.1
  have w := r2.self_of_nhds.2
  rw [c.left_inv q.1] at w
  rw [w, smul_smul, smul_smul] at e
  have e2 := smul_left_injective ℂ (w214124.nz i) e
  have f := ((o.w214124 n N p (fun _ => s⁻¹ • D) _ i).2.2.2.2.2.2.2 p' (fun _ => s'⁻¹ • D') (c' ∘ c.symm) r (s'⁻¹ * (b * s))
    (by rw [k]; exact q'.2.self_of_nhds.1) t r1 (r2.mono fun _ a => a.2)).2 (by
      rw [e', smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc]
      congr 2
      field_simp
      linear_combination -e2)
  rw [k] at f
  rw [f, (w560602 c c' (a1 c hc).1 (a1 c' hc').1 z ⟨q.1, q'.1⟩).2.2.2.1]
  exact congrArg (v159054 c c' (c z)) (DFunLike.congr_fun (a3 c (a1 c hc).1 _ (c.map_source q.1)).2.1 _)
end w675311.w776185.w621919

namespace w675311.w776185
theorem w027160 : w042025 → w208993 → w598930 := by
  intro o pa σ J J' _ _ p U G G' P w321856 G₁ g f₁ ga hg y m Z ε X ε₁ ψ v μ ν i₀ _ _ _ v₀ _
  have A := pa σ J J' p U G G' P w321856 G₁ g f₁ ga hg y m
  suffices h : ∀ (i : Fin σ.r) (z : Z.M), ∃ w : E σ.n, ∀ x η β (c' : w289150 σ.n X.M) p₁ (s : ℂ), ε z = w314679 x →
      w698218 (G' y) (w219778 σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → w660551 c' → w478944 (G₁ y) ε₁ c' p₁ (ψ i z) →
      push P g β i (x, y) = s • p₁ (c' (ψ i z)) → w255332 c' (c' (ψ i z)) w =
        w142141 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z)) by
    choose w hw using h
    exact ⟨w, fun z i => hw i z⟩
  intro i z
  by_contra n
  have n0 := not_exists.1 n 0
  simp only [not_forall] at n0
  obtain ⟨x, η, β, c, q, s, a1, a2, a3, w560602, w531508, w142267, -⟩ := n0
  refine n ⟨toP c (c (ψ i z)) (w142141 q (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c (ψ i z))),
    fun x' η' β' c' q' s' w747348 w583709 w462446 w810668 w623347 w355749 => ?_⟩
  obtain ⟨a, a0, rfl⟩ := (((o.w453604 _ _ (G' y) x).2.2.2.1 a2.1.1).2.2 x' w583709.1.1).1 (a1.symm.trans w747348)
  obtain ⟨b, rfl⟩ := w621919.w831843 o.w453604 i₀.form v₀.1 a0 a2 w583709
  obtain ⟨a', b', e, e'⟩ := ((A x a2.1 β i a3).2.2 v η a2.2.1).2 β' a b a0 w462446
  rw [w142267] at e e'
  exact w621919.v224196 o w560602 w810668 w531508 w623347 (left_ne_zero_of_smul (w142267.symm.trans_ne (A x a2.1 β i a3).2.1.1))
    (left_ne_zero_of_smul (w355749.symm.trans_ne (A _ w583709.1 β' i w462446).2.1.1)) (w355749.symm.trans e) e'
end w675311.w776185
