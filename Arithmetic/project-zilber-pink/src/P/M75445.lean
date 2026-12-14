import P.M73985
import P.M62294

set_option autoImplicit false
noncomputable section
namespace w399838.w059462.w038516
open Matrix w581521 w581521.L w581521.w240050.w620167 w581521.w926680 w581521.w926680.A w581521.w569026 w581521.w569026.w708367
open W (w137743 w093127 w039537)

theorem w691979 {m n : ℕ} {A : w427199 m ℚ} {B : w427199 n ℚ} {ι : Matrix (Fin m) (Fin n) ℚ} (h : A * ι = ι * B) (P : Polynomial ℤ) :
    Polynomial.aeval A P * ι = ι * Polynomial.aeval B P := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add p q a b => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, a, b]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem v104270 {n : ℕ} (T : w427199 n ℚ) (P : Polynomial ℤ) : Polynomial.aeval (w093127 T) P = w093127 (Polynomial.aeval T P) :=
  let φ : w427199 n ℚ →+* w427199 n ℝ := (Rat.castHom ℝ).mapMatrix
  Polynomial.aeval_algHom_apply (⟨φ, fun a => by simp⟩ : w427199 n ℚ →ₐ[ℤ] w427199 n ℝ) T P
theorem w678970 : w492672 := fun _ _ _ _ _ _ _ T b h c a => a.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  rw [v104270, v584265 b (t := 0) (fun ω w => (w691979 (c ω w).symm P).symm) (fun _ _ => by simp)
    (by rw [w691979 h, k.2.2.2, Matrix.mul_zero, Matrix.zero_mul])]
  exact Matrix.map_zero _ Rat.cast_zero⟩

theorem v159054 {D₀ D : w063846} {b y y' t t' P P'} {π : Matrix (Fin D.n) (Fin D₀.n) ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
    (h1 : ∀ x, P' *ᵥ x = x → π *ᵥ s *ᵥ x = x ∧ P *ᵥ s *ᵥ x = s *ᵥ x ∧ (x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 → (s *ᵥ x) ⬝ᵥ w825663 D₀.L ℝ *ᵥ s *ᵥ x = 0))
    (h2 : ∀ v, ad D.L ℝ (π *ᵥ v) = π * ad D₀.L ℝ v * s) (h3 : ad D.L ℝ y' * π = π * ad D₀.L ℝ y) (h4 : t' * π = π * t)
    (h5 : ∀ u, w770535 D y' (π *ᵥ u) ≤ w770535 D₀ y u) (w911673 : ∀ v x z, w770535 D y' (π *ᵥ (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z)) = w770535 D₀ y (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z))
    (h : w641319 b D₀ y t P) : w641319 b D y' t' P' := fun W n w => by
  obtain ⟨_, ⟨u, rfl⟩, a1, a2, _, ⟨x, m, rfl⟩, a3, w560602⟩ := h (W.map s.mulVecLin)
    (fun z => n ((Submodule.eq_bot_iff _).2 fun x o => by rw [← (h1 x (w x o).1).1, show s *ᵥ x = 0 from z.le ⟨x, o, rfl⟩, mulVec_zero]))
    (by rintro _ ⟨x, o, rfl⟩; exact ⟨(h1 x (w x o).1).2.1, (h1 x (w x o).1).2.2 (w x o).2⟩)
  simp only [mulVecLin_apply] at a1 a2 a3 w560602
  refine ⟨π *ᵥ ad D₀.L ℝ y *ᵥ u, ⟨π *ᵥ u, by rw [mulVecLin_apply, mulVec_mulVec, h3, mulVec_mulVec]⟩,
    by rw [mulVec_mulVec _ t', h4, ← mulVec_mulVec, a1], (h5 _).trans a2, x, m, ((h1 x (w x m).1).1 ▸ h5 (s *ᵥ x) :).trans a3, fun z o => ?_⟩
  have := w560602 (s *ᵥ z) ⟨z, o, rfl⟩
  rwa [← w911673, mulVec_sub, (h1 z (w z o).1).1, mulVec_mulVec _ π, mulVec_mulVec x, ← h2] at this

theorem w957785 : w084672 := fun D b y t l P α a c p h => by
  have i : Is D.L D.L α α⁻¹ := ⟨mul_nonsing_inv _ a.1, a.2⟩
  have e : ∀ A, α⁻¹ * (α * A) = A := fun A => by rw [← mul_assoc, i.e', one_mul]
  have q := fun u => i.w770535 (m := D.mem) (m' := D.mem) y u
  refine ⟨⟨fun z => p.1 ?_, by rw [mul_assoc, mul_assoc α P α⁻¹, e, mul_assoc, ← mul_assoc P, p.2.1], fun x => ?_⟩,
    v159054 (fun x k => ⟨i.symm.v153197 x, ?_, fun z => ?_⟩) i.ad (i.h y).symm c (fun u => (q u).le) (fun _ _ _ => q _) h⟩
  · rw [← e P, ← mul_one (α * P), ← i.e', ← mul_assoc (α * P), z, zero_mul, mul_zero]
  · rw [← i.symm.v153197 x, i.ad]
    simp only [mul_assoc, e]
    rw [← mul_assoc P, p.2.2, mul_assoc]
  · conv_rhs => rw [← k, mulVec_mulVec, mul_assoc, e, ← mulVec_mulVec]
  · rwa [← i.symm.w825663, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose] at z

theorem w499272 : w764964 := fun D₀ D ι N Y c y t₀ t P s₀ s₁ b m E _ E' ⟨p2, w042049, p1⟩ h => by
  obtain ⟨r, e, s, p, -, -, S, k⟩ := v452872 s₀ s₁ b
  obtain ⟨r₀, f, q, f1, -⟩ := w686778 D₀
  obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
    (by rwa [← Finset.mul_sum, f1, mul_one])
  obtain ⟨a, u⟩ := (q j).2.2.2 P fun x => (p1 x).symm
  have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
    (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, w042049])
  obtain ⟨⟨i, g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (w951349 s₁).ne'))).1
  have w454102 := w603763 (S i)
  refine ⟨e i, ⟨(p i).2.2.1, (p i).2.1, fun x => ((p i).1 x).symm⟩, v159054 (π := e i * w343542 ι) (s := s i) (fun x w247127 =>
    ⟨by rw [mulVec_mulVec, (S i).w603763, w247127], by rw [mulVec_mulVec, ← w454102, g, ← Matrix.mul_assoc, u'], fun w187560 => ?_⟩) (S i).ad ?_ ?_
    (fun v => (w448063.w534447 (p i) (S i) y v).trans_le (w448063.w630627 m (S i).pm.1 (S i).pm.2.1 v)) (fun v x w => ?_) h⟩
  · rw [w891079, ← w247127, ← (S i).w603763, ← mulVec_mulVec, (S i).ad, ← Matrix.mul_assoc, trace_mul_comm] at w187560
    have A := (S i).pm.1.ad (s i *ᵥ x)
    rw [mulVec_mulVec, w454102] at A
    exact (w891079 _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using w187560))
  · rw [← Matrix.mul_assoc, (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, w381899 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩]; rfl
  · change w343542 t * _ = _ * w343542 t₀
    rw [← Matrix.mul_assoc, ← w207129 E' (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, ← w932100, E, w932100]
  · rw [w448063.w534447 (p i) (S i), mulVec_sub, mulVec_mulVec _ (_ * _) (ad _ _ _), ← (S i).pm.1, ← mulVec_mulVec _ (ad _ _ _),
      mulVec_mulVec x (_ * _), mulVec_mulVec w, w454102]

end w399838.w059462.w038516
