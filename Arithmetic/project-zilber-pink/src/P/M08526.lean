import P.M81994
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w175273.v074069.w062698
open Matrix Complex w581521 w581521.L
open w810138 (v460876 w300491 w238469 w040329 w499241 v804937)
open w228282 (v602622 w601501 v453658 w683382 w694113 v708981 low w982834 w833695 v918804 w340883 v749107 w819929 w867821 w907858 w781981 w772616 w599178)
variable {n g r : ℕ}

section
variable {γ X : v460876 g ℝ} (h : γ ∈ symplecticGroup (Fin g) ℝ)
include h
theorem w674330 : γ * γ⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det h)
theorem w399631 : γ⁻¹ * γ = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det h)
theorem v745273 {A B : v460876 g ℝ} (e : A * γ = B * γ) : A = B := by rw [← mul_one A, ← w674330 h, ← mul_assoc, e, mul_assoc, w674330 h, mul_one]
theorem w917840 : γᵀ * J (Fin g) ℝ = J (Fin g) ℝ * γ⁻¹ := v745273 h (by rw [SymplecticGroup.mem_iff'.1 h, mul_assoc, w399631 h, mul_one])
theorem w560522 : J (Fin g) ℝ * γ = γ⁻¹ᵀ * J (Fin g) ℝ := by
  conv_rhs => rw [← SymplecticGroup.mem_iff'.1 h, ← mul_assoc, ← mul_assoc, ← transpose_mul, w674330 h, transpose_one, one_mul]
theorem w551116 : γ⁻¹ ∈ symplecticGroup (Fin g) ℝ := SymplecticGroup.mem_iff'.2 (by rw [← w560522 h, mul_assoc, w674330 h, mul_one])
theorem w020431 (x : w238469 X) : w238469 (γ * X * γ⁻¹) := by
  rw [w238469] at x ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) γ⁻¹ᵀ * x * γ⁻¹ + γ⁻¹ᵀ * Xᵀ * w917840 h + w560522 h * X * γ⁻¹
theorem w242256 (p q : w772616 g r ℝ) : w601501 (γ * p) (γ * q) = w601501 p q := by
  have e : ∀ p q : w772616 g r ℝ, (γ * p)ᵀ * J (Fin g) ℝ * (γ * q) = pᵀ * J (Fin g) ℝ * q := fun p q => by
    rw [transpose_mul, Matrix.mul_assoc pᵀ, w917840 h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, w399631 h, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [w601501, w601501, e, e]
end
theorem w505689 {X : v460876 g ℝ} (x : w238469 X) (p q : w772616 g r ℝ) : w601501 p (X * q) = -(qᵀ * (J (Fin g) ℝ * X) * p) - pᵀ * (J (Fin g) ℝ * X) * q := by
  rw [w601501, transpose_mul, Matrix.mul_assoc qᵀ, eq_neg_of_add_eq_zero_left x]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
theorem w402914 (p q : w772616 g r ℝ) : w601501 p (-q) = -w601501 p q := by
  simp only [w601501, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]; abel
theorem w739279 {τ : w300491 g} (h : τ ∈ w499241 g) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, w040329 τ * γ = γ * J (Fin g) ℝ := by
  obtain ⟨P', P, -, i', e, -⟩ := w450089 h.2 (T := 1) (by simp)
  have i := mul_eq_one_comm.1 i'
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have t' := mul_eq_one_comm.1 t
  have x : (τ.map re)ᵀ = τ.map re := h.1.map re
  have y : (τ.map im)⁻¹ = P' * P'ᵀ := inv_eq_left_inv (by rw [e, mul_assoc, ← mul_assoc P'ᵀ, t', one_mul, i'])
  refine ⟨fromBlocks Pᵀ (τ.map re * P') 0 P', SymplecticGroup.mem_iff.2 ?_, ?_⟩
  · simp [J, fromBlocks_transpose, fromBlocks_multiply, mul_assoc, ← mul_assoc Pᵀ, i', t, x]
  · rw [w040329, y, e]
    simp [J, fromBlocks_multiply, mul_assoc, add_mul, t', i]

theorem w173152 (c : ℝ) (a : v460876 g ℝ) (v : w772616 g r ℝ) (S : w599178 r ℝ) : v708981 (v602622 c a v S) = v602622 (c : ℂ) (v708981 a) (v708981 v) (v708981 S) := by
  have e : ∀ i j, ((J (Fin g) ℝ i j : ℝ) : ℂ) = J (Fin g) ℂ i j := by rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
    simp [v708981, v602622, w683382, mul_apply, e, one_apply, apply_ite ofReal]
def v526853 (X : v460876 g ℝ) (v : w772616 g r ℝ) (B : w599178 r ℝ) : v460876 (g + r) ℝ := v602622 0 X (-(X * v)) (-((2 : ℝ) • B) - (2 : ℝ)⁻¹ • w601501 v (X * v))
def w794519 (v : w772616 g r ℝ) (A : w599178 r ℝ) : v460876 (g + r) ℝ := v602622 1 0 v ((2 : ℝ) • A)
def w804753 (μ : w295602 n ℂ) : w295602 n ℝ := fun i => -2 * (μ i).im
def w596062 (μ : w295602 n ℂ) : w295602 n ℝ := fun i => 2 * (μ i).re
theorem w655922 (a : w427199 n ℝ) (μ : w295602 n ℂ) : w804753 (a.map ofReal *ᵥ μ) = a *ᵥ w804753 μ := by
  ext i; simp [w804753, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem w654393 (a : w427199 n ℝ) (μ : w295602 n ℂ) : w596062 (a.map ofReal *ᵥ μ) = a *ᵥ w596062 μ := by
  ext i; simp [w596062, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem w728920 : w238469 (0 : v460876 g ℝ) := by simp [w238469]

variable {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} {T : w300491 (g + r)} {μ : w295602 n ℂ} {p : v460876 (g + r) ℝ} {a : w427199 n ℝ}
theorem w737414 (w064955 : w819929) (w882884 : w781981) : w588642 ρ T μ ↔ T ∈ w982834 g r ∧ v857391 ρ ℝ (w804753 μ) = v526853 (w040329 (v918804 T)) (w340883 T) ((w833695 T).map im) ∧
    v857391 ρ ℝ (w596062 μ) = w794519 (w340883 T) ((w833695 T).map re) := and_congr_right fun h => by
  have k : ∀ x : w295602 n ℝ, v857391 ρ ℂ (v337716 x) = v708981 (v857391 ρ ℝ x) := fun x => by
    ext; simp [v857391, v708981, v337716, Fintype.linearCombination_apply, Matrix.sum_apply]
  have e : (2 * I) • μ = v337716 (w804753 μ) + I • v337716 (w596062 μ) := funext fun i => Complex.ext (by simp [v337716, w804753, w596062]) (by simp [v337716, w804753, w596062])
  have f : w228282.w779923 T = v708981 (v526853 (w040329 (v918804 T)) (w340883 T) ((w833695 T).map im)) + I • v708981 (w794519 (w340883 T) ((w833695 T).map re)) := by
    rw [(w882884 g r T h).2.2.1, v526853, w794519, w173152, w173152, ((w064955 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    generalize w601501 (w340883 T) (w040329 (v918804 T) * w340883 T) = K
    generalize w040329 (v918804 T) * w340883 T = W
    congr 1
    · simp
    all_goals ext i j; refine Complex.ext ?_ ?_ <;> simp [v708981]
  rw [f, ← map_smul, e, map_add, map_smul, k, k, eq_comm]
  simp [← Matrix.ext_iff, v708981, Complex.ext_iff, forall_and]

theorem v481252 (l : v804937) (w064955 : w819929) (M2 : w867821) (w654583 : w907858) (w882884 : w781981) {γ : v460876 g ℝ} (s : γ ∈ symplecticGroup (Fin g) ℝ) {b : w772616 g r ℝ}
    {c : w599178 r ℝ} (cs : c.IsSymm) (A : w691908 ρ ℝ (v453658 γ b c) a) (h : w588642 ρ T μ) {τ : w300491 g} (t : τ ∈ w499241 g) (e : w040329 τ = γ * w040329 (v918804 T) * γ⁻¹) :
    w588642 ρ (v749107 τ (γ * w340883 T + b) (w833695 T + v708981 (c + (2 : ℝ)⁻¹ • w601501 b (γ * w340883 T)))) (a.map ofReal *ᵥ μ) := by
  obtain ⟨m, x, y⟩ := (w737414 w064955 w882884).1 h
  obtain ⟨m', p1, p2, w042049, -⟩ := (w654583 g r).2.1 τ t (γ * w340883 T + b) _ (((w654583 g r).1 T m).2.1.add
    ((cs.add (((w064955 g r).1 ℝ 0 0 0 0 0 b (γ * w340883 T) 0 0).2.2.2.1.smul (2 : ℝ)⁻¹)).map ofReal))
  have k := (((M2 g r).1 ℝ).2.2 γ s b c).2.2
  have w : γ * (w040329 (v918804 T) * w340883 T) = w040329 τ * (γ * w340883 T) := by
    rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, w399631 s, Matrix.one_mul]
  refine (w737414 w064955 w882884).2 ⟨m', v745273 A.1 ?_, v745273 A.1 ?_⟩
  · erw [p1, p2, w042049]
    rw [w655922, A.2.2, x, v526853, k _ _ _ _ ((l g).1 (v918804 T) m.2).2.1, v526853, ← e, ← w242256 s (w340883 T), Matrix.mul_neg, w, w402914]
    congr 2
    · rw [Matrix.mul_add]; module
    · rw [show (w833695 T + (c + (2 : ℝ)⁻¹ • w601501 b (γ * w340883 T)).map ofReal).map im = (w833695 T).map im from by ext; simp [-ofReal_add]]
      simp only [w505689 ((l g).1 _ t).2.1]
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
      module
  · erw [p2, w042049]
    rw [w654393, A.2.2, y, w794519, k _ _ _ _ w728920, w794519]
    congr 2
    · simp
    · simp
    · rw [show (w833695 T + (c + (2 : ℝ)⁻¹ • w601501 b (γ * w340883 T)).map ofReal).map re = (w833695 T).map re + (c + (2 : ℝ)⁻¹ • w601501 b (γ * w340883 T)) from by
        ext; simp [-ofReal_add], show w601501 b (γ * 0 * γ⁻¹ * b) = 0 by simp [w601501]]
      module

theorem w433995 (l : v804937) (w064955 : w819929) (M2 : w867821) (w654583 : w907858) (w882884 : w781981)
    (ce : ∀ g (X : v460876 g ℝ), X * X = -1 → (-(J (Fin g) ℝ * X)).PosDef → ∃ τ ∈ w499241 g, w040329 τ = X) (w910061 : w748115) (w715738 : w188430) : w924645 := by
  intro n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨inj, w370625, w059037, -, -, g2⟩ := w910061 n g r 𝔲 D ρ P ℝ
  have w293545 := (w715738 n g r 𝔲 D ρ T₀ μ₀ P h₀).2
  have keep : ∀ p a, w691908 ρ ℝ p a → ∀ μ ∈ v202846 D μ₀, a.map ofReal *ᵥ μ ∈ v202846 D μ₀ := fun p a A μ m => by
    obtain ⟨γ, s, b, c, cs, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
    obtain ⟨T, h⟩ := (w293545 μ).1 m
    obtain ⟨w087246, -, w105579, -⟩ := (l g).1 (v918804 T) h.1.2
    obtain ⟨τ, t, e⟩ := ce g (γ * w040329 (v918804 T) * γ⁻¹) (by
      linear_combination (norm := noncomm_ring) γ * w040329 (v918804 T) * w399631 s * w040329 (v918804 T) * γ⁻¹ + γ * w087246 * γ⁻¹ - w674330 s) (by
      have := w105579.conjTranspose_mul_mul_same (B := γ⁻¹) (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (w399631 s)))
      rwa [conjTranspose_eq_transpose_of_trivial, w810138.w814766, mul_neg, neg_mul, ← mul_assoc, ← w560522 s, mul_assoc (J _ _), mul_assoc (J _ _)] at this)
    exact (w293545 _).2 ⟨_, v481252 l w064955 M2 w654583 w882884 s cs A h t e⟩
  have w499190 : ∀ T μ, w588642 ρ T μ → v857391 ρ ℝ (ad D.L ℝ (w596062 μ) *ᵥ w804753 μ) = v602622 0 0 0 ((4 : ℝ) • (w833695 T).map im) := fun T μ h => by
    obtain ⟨m, x, y⟩ := (w737414 w064955 w882884).1 h
    rw [w059037, x, y, v526853, w794519, ((w064955 g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 w728920 ((l g).1 (v918804 T) m.2).2.1, w402914]
    congr 1
    · simp
    · simp
    · module
  refine ⟨fun p a A => ?_, fun T μ h e => ?_, fun a A T μ T' h h' => ?_⟩
  · have u : IsUnit a := mulVec_injective_iff_isUnit.1 fun x y e => inj (by
      rw [← one_mul (v857391 ρ ℝ x), ← w399631 A.1, mul_assoc, ← A.2.2, show a *ᵥ x = a *ᵥ y from e, A.2.2, ← mul_assoc, w399631 A.1, one_mul])
    have d := (isUnit_iff_isUnit_det a).1 u
    refine ⟨d.ne_zero, fun x => mulVec_injective (funext fun y => inj (v745273 A.1 ?_)), fun x m => inj (v745273 A.1 ?_),
      (Set.image_subset_iff.2 (keep p a A)).antisymm fun μ m => ⟨_, keep p⁻¹ a⁻¹ ⟨w551116 A.1, fun j => ?_, fun x => v745273 A.1 ?_⟩ μ m, ?_⟩⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, A.2.2, w059037, w059037]
      linear_combination (norm := noncomm_ring) v857391 ρ ℝ (a *ᵥ y) * A.2.2 x + A.2.2 y * v857391 ρ ℝ x - v857391 ρ ℝ (a *ᵥ x) * A.2.2 y - A.2.2 x * v857391 ρ ℝ y
    · obtain ⟨S, e⟩ := (g2 x).1 m
      obtain ⟨γ, s, b, c, -, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
      rw [A.2.2, e, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ w728920]
      simp [w601501]
    · conv_lhs => rw [← A.2.1 j, mulVec_mulVec, w399631 A.1, one_mulVec]
    · have := A.2.2 (a⁻¹ *ᵥ x)
      rw [mulVec_mulVec, mul_nonsing_inv a d, one_mulVec] at this
      rw [mul_assoc, w399631 A.1, mul_one, mul_assoc, this, ← mul_assoc, w399631 A.1, one_mul]
    · show ofRealHom.mapMatrix a *ᵥ ofRealHom.mapMatrix a⁻¹ *ᵥ μ = μ
      rw [mulVec_mulVec, ← map_mul, mul_nonsing_inv a d, map_one, one_mulVec]
  · obtain ⟨α, s, f⟩ := w739279 (τ := v918804 T) h.1.2
    obtain ⟨β, s', f'⟩ := w739279 (τ := v918804 T₀) h₀.1.2
    obtain ⟨γ, s, f⟩ : ∃ γ ∈ symplecticGroup (Fin g) ℝ, w040329 (v918804 T₀) = γ * w040329 (v918804 T) * γ⁻¹ :=
      have k := mul_mem s' (w551116 s)
      ⟨_, k, v745273 k (by
        rw [mul_assoc _ _ (β * α⁻¹), w399631 k, mul_one, ← mul_assoc, f']
        exact v745273 s (by rw [mul_assoc, w399631 s, mul_one, mul_assoc, f, mul_assoc, ← mul_assoc α⁻¹, w399631 s, one_mul]))⟩
    have bs := fun p q : w772616 g r ℝ => ((w064955 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1
    obtain ⟨b, w779527⟩ : ∃ b, γ * w340883 T + b = w340883 T₀ := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨c, cs, w382967⟩ : ∃ c : w599178 r ℝ, c.IsSymm ∧ w833695 T + v708981 (c + (2 : ℝ)⁻¹ • w601501 b (γ * w340883 T)) = w833695 T₀ :=
      ⟨(w833695 T₀ - w833695 T).map re - _, ((((w654583 g r).1 _ h₀.1).2.1.sub ((w654583 g r).1 _ h.1).2.1).map re).sub ((bs _ _).smul _), by
        rw [sub_add_cancel]
        exact Matrix.ext fun i j => Complex.ext (by simp [v708981]) (by simpa [v708981] using congrFun₂ e i j)⟩
    have k : ∀ x, ∃ y, v857391 ρ ℝ y * v453658 γ b c = v453658 γ b c * v857391 ρ ℝ x := fun x => by
      obtain ⟨t, X, v, S, a, a', q⟩ := (w370625 _).1 ⟨x, rfl⟩
      rw [q, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ a]
      exact ((w370625 _).2 ⟨_, _, _, _, w020431 s a, ((a'.add (bs _ _)).sub ((bs _ _).smul _)).add (cs.smul _), rfl⟩).imp fun _ z => by rw [z]
    choose y hy using fun i => k (Pi.single i 1)
    have q := (((M2 g r).1 ℝ).1 _).2 ⟨γ, s, b, c, cs, rfl⟩
    have A : w691908 ρ ℝ (v453658 γ b c) (of y)ᵀ := ⟨q.1, q.2, fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [show (of y)ᵀ *ᵥ x = ∑ i, x i • y i from by ext; simp [mulVec, dotProduct, mul_comm]]
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hy]⟩
    have := v481252 l w064955 M2 w654583 w882884 s cs A h h₀.1.2 f
    erw [w779527, w382967, ((w654583 g r).1 _ h₀.1).1] at this
    exact ⟨_, _, A, (w910061 n g r 𝔲 D ρ P ℂ).1 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (this.2.symm.trans h₀.2))⟩
  · have e := w499190 _ _ h'
    rw [w655922, w654393, mulVec_mulVec, ← A.2.1, ← mulVec_mulVec, A.2.2.1 _ ((g2 _).2 ⟨_, w499190 _ _ h⟩), w499190 _ _ h] at e
    exact smul_right_injective _ four_ne_zero (((w064955 g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.1.1 e).2.2.2.symm

end w175273.v074069.w062698
