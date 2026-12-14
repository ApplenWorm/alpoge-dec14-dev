import P.M58463
import P.M86607
import P.M58312
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix w581521.w380013 w581521.w380013.K w581521.L Filter Topology w581521.w234091 w581521.w234091.v747052
open w692049 (w042895 v558972 v080436 w277309)
open w933418 (w940399 v159054 v083616)
variable {D : w063846} {C : D.v410370} {p : ℕ}
section
variable {s : w681938} {E E' : w196953 s D} {q : w427199 s.s.N ℂ} {Z : w295602 s.s.N ℂ} {y : w295602 D.n ℝ}
end
theorem w478576 (pd : v499387) (w779923 : w628073) (lp : w689893) (w384715 : w356848) (w485162 : F.w814132) : w684763 := fun ln w962180 w353206 pos li D C g w996693 => by
  obtain ⟨c₁, h, pos⟩ := pos D C g w996693
  obtain ⟨c₂, -, li⟩ := li D C g w996693
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have w382937 := ((p2 _ _ (((p2 U h l).2 _ (w403997 (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have w404413 := ((p2 _ _ (((p2 U' h' l').2 _ (w403997 (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := w449071 (j := 1) s
  obtain ⟨Z', s', z⟩ := w449071 (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 v387606.ne_zero)) z
  subst e1
  have w603763 := (p2 U h l).1 M k y E a
  have w694113 : h⁻¹ * E' * v083616 α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have w033666 : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := w335543 (q := h'⁻¹ * h) (w930579 w603763 b w694113) (by rw [w033666]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := w267591 ln w603763 s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : w433119 e.tow681938 (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => v159054 α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (v071449 e.tow681938 · · (v159054 α (w z))) w033666 (mulVec_smul _ z Z)).mp (w485094 (w844043 u b w694113) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, w085608, f1⟩ := (w962180 D C p e.v k₀ M wt m.1 m.2.1).2.1 x w382937
  obtain ⟨κ', f', w176980, w611070⟩ := (w962180 D C p e.v k₀ M wt m.1 m.2.1).2.1 x' w404413
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (w611070 a)
  obtain ⟨v, w573381⟩ := w977724 w353206 e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [w573381]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [w573381]) r'
  refine w071755 (C := C) pd w779923 lp w384715 w485162 b m.1 m.2.1 w382937 w404413 fun j P w630743 u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← w905297 w630743]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (v159054 α (w z)) * C.θ M (v159054 α (w z)) a.2 /
    C.θ 3 (v159054 α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact w260881 (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x w382937)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero w085608 (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero w176980 (pow_ne_zero _ (s2' a).1.2.1))))
end w581521.w438664.Q
