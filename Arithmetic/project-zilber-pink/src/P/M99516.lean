import P.M58032
import P.M23200

set_option autoImplicit false
noncomputable section
namespace w175273.v074069.w574571
open Matrix w581521.w234091 w581521.w234091.w236753
open w810138 (v460876 w613553 w467740 w238469 v886128 toR)
open w228282 (v602622 w601501 v453658 w683382 w694113 w772616 w599178 w155687 w819929 w867821 w781981 low w419489 v599993 w769232 w982834 toC)
variable {g r : ℕ} {c c' t : ℚ} {a a' : v460876 g ℚ} {v v' u b : w772616 g r ℚ} {S S' : w599178 r ℚ}

theorem w215329 (j : Fin r) (h : ∀ u : w772616 g r ℚ, a * u = a' * u) : a = a' := by
  ext i k
  simpa using congrFun₂ (h (single k j 1)) i j
theorem v253188 (h : ∀ q : w772616 g r ℚ, (vᵀ * J (Fin g) ℚ * q).trace = (v'ᵀ * J (Fin g) ℚ * q).trace) : v = v' := by
  have := congrArg (· * J (Fin g) ℚ) (ext_iff_trace_mul_right.2 h)
  simpa only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_inj, transpose_inj] using this
theorem v042171 (h : S.IsSymm) (p q : w772616 g r ℚ) : (S * w601501 p q).trace = -2 * ((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
  have e : (S * (qᵀ * J (Fin g) ℚ * p)).trace = -((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
    rw [trace_mul_comm, ← trace_transpose, Matrix.mul_assoc, transpose_mul, transpose_mul qᵀ, J_transpose, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
  rw [w601501, Matrix.mul_sub, trace_sub, e, transpose_mul, h.eq]
  simp only [Matrix.mul_assoc]
  ring
theorem v957874 (j : Fin r) (α : w772616 g r ℚ →ₗ[ℚ] w772616 g r ℚ) (h : ∀ m : w599178 r ℚ, m.IsSymm → ∀ p, α (p * m) = α p * m) (p : w772616 g r ℚ) :
    α p = (of fun i k => α (single k j 1) i j : v460876 g ℚ) * p := by
  have s : ∀ (k : Fin r) (p : w772616 g r ℚ), α (p * (single j k 1 : w599178 r ℚ)) = α p * (single j k 1 : w599178 r ℚ) := fun k p => by
    by_cases e : j = k
    · exact h _ (by simp [IsSymm, e]) p
    · have : (single j k 1 : w599178 r ℚ) = single j j 1 * (single j k 1 + single k j 1) := by simp [mul_add, e]
      rw [this, ← Matrix.mul_assoc, h _ (by simp [IsSymm, add_comm]), h _ (by simp [IsSymm]),   Matrix.mul_assoc]
  induction p using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q a b => rw [map_add, a, b, Matrix.mul_add]
  | h_std_basis i k x =>
    have : (single i k x : w772616 g r ℚ) = x • ((single i j 1 : w772616 g r ℚ) * (single j k 1 : w599178 r ℚ)) := by simp
    conv_lhs => rw [this, map_smul, s]
    ext a b
    by_cases e : b = k <;> simp [e, mul_comm]
def w165243 : v460876 (g + r) ℚ →ₗ[ℚ] w772616 g r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => w694113 g r (.inl i)) fun j => w694113 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def pS : v460876 (g + r) ℚ →ₗ[ℚ] w599178 r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => w694113 g r (.inr (.inl i))) fun j => w694113 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem w779836 : w165243 (v602622 c a v S) = v := by ext; change v602622 c a v S _ _ = _; simp [v602622, w683382]
theorem w684772 : pS (v602622 c a v S) = S := by ext; change v602622 c a v S _ _ = _; simp [v602622, w683382]
theorem w755547 : w601501 v 0 = 0 := by simp [w601501]
theorem v356608 : w238469 (0 : v460876 g ℚ) := by simp [w238469]
structure w954675 (φ : v460876 (g + r) ℚ →ₗ[ℚ] v460876 (g + r) ℚ) : Prop where
  par : ∀ A, w155687 A → w155687 (φ A)
  w059037 : ∀ A B, w155687 A → w155687 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A
  w020667 : ∀ B, w155687 B → ∃ A, w155687 A ∧ φ A = B
  fix : ∀ S : w599178 r ℚ, S.IsSymm → φ (v602622 0 0 0 S) = v602622 0 0 0 S
section
variable (M : w819929)
include M
theorem inj : v602622 c a v S = v602622 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1
theorem w419095 (v v' : w772616 g r ℚ) : (w601501 v v').IsSymm := ((M g r).1 ℚ 0 0 0 0 0 v v' 0 0).2.2.2.1
theorem w059037 (p : w238469 a) (p' : w238469 a') : v602622 c a v S * v602622 c' a' v' S' - v602622 c' a' v' S' * v602622 c a v S =
    v602622 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (w601501 v v' + (2 * c') • S - (2 * c) • S') :=
  ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p'
theorem w747348 (p : w238469 a) : v602622 t a v S * v602622 0 0 u S' - v602622 0 0 u S' * v602622 t a v S = v602622 0 0 (a * u - t • u) (w601501 v u - (2 * t) • S') := by
  rw [w059037 M p v356608]; simp
theorem w583709 (p : w238469 a) : v602622 t a v S * v602622 1 0 b S' - v602622 1 0 b S' * v602622 t a v S =
    v602622 0 0 (a * b + v - t • b) (w601501 v b + (2 : ℚ) • S - (2 * t) • S') := by
  rw [w059037 M p v356608]; simp
theorem add : v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 ℚ c c' 1 a a' v v' S S').1
theorem smul : t • v602622 c a v S = v602622 (t * c) (t • a) (t • v) (t • S) := by
  have z : v602622 (0 : ℚ) (0 : v460876 g ℚ) (0 : w772616 g r ℚ) 0 = 0 := by simpa using ((M g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simpa [z] using ((M g r).1 ℚ 0 c t 0 a 0 v 0 S).1
theorem v477196 {A : v460876 (g + r) ℚ} : w155687 A ↔ ∃ c a v S, w238469 a ∧ S.IsSymm ∧ A = v602622 c a v S :=
  ⟨fun ⟨p, c, q⟩ => ⟨-c, ((M g r).2.1 ℚ A (-c)).1 ⟨p, by simpa using q⟩⟩,
    fun ⟨c, q⟩ => let ⟨p, q⟩ := ((M g r).2.1 ℚ A c).2 q; ⟨p, _, q⟩⟩
theorem P (c : ℚ) (v : w772616 g r ℚ) (p : w238469 a) (q : S.IsSymm) : w155687 (v602622 c a v S) := (v477196 M).2 ⟨c, a, v, S, p, q, rfl⟩
def w684269 : w772616 g r ℚ →ₗ[ℚ] v460876 (g + r) ℚ :=
  ⟨⟨fun v => v602622 0 0 v 0, fun v w => by rw [add M]; simp⟩, fun t v => by rw [smul M]; simp⟩
variable (j : Fin r) {φ : v460876 (g + r) ℚ →ₗ[ℚ] v460876 (g + r) ℚ} (h : w954675 φ)
include j h
theorem E (c : ℚ) (v : w772616 g r ℚ) (p : w238469 a) (q : S.IsSymm) : ∃ a' v' S', w238469 a' ∧ S'.IsSymm ∧ φ (v602622 c a v S) = v602622 c a' v' S' := by
  obtain ⟨c', a', v', S', p', q', e⟩ := (v477196 M).1 (h.par _ (P M c v p q))
  have := h.w059037 _ _ (P M c v p q) (P M 0 0 v356608 isSymm_one)
  rw [e, h.fix _ isSymm_one, w747348 M p, w747348 M p'] at this
  simp only [Matrix.mul_zero, smul_zero, sub_zero, w755547, zero_sub] at this
  rw [h.fix _ (isSymm_one.smul _).neg, inj M] at this
  obtain rfl : c = c' := by simpa using congrFun₂ this.2.2.2 j j
  exact ⟨a', v', S', p', q', e⟩
theorem w314287 (v : w772616 g r ℚ) : ∃ v' S', φ (v602622 0 0 v 0) = v602622 0 0 v' S' := by
  obtain ⟨a, v', S', p, q, e⟩ := E M j h 0 v v356608 isSymm_zero
  have D : ∀ b (u : w772616 g r ℚ), w238469 b → (b * a - a * b) * a - a * (b * a - a * b) = 0 ∧
      (b * a - a * b) * v' - a * (b * v' - a * u) = 0 := fun b u pb => by
    obtain ⟨y, w978985, w445233⟩ := h.w020667 _ (P M 0 u pb isSymm_zero)
    obtain ⟨t, a₀, v₀, S₀, p₀, q₀, rfl⟩ := (v477196 M).1 w978985
    have w456038 := h.w059037 _ _ w978985 (P M 0 v v356608 isSymm_zero)
    rw [w747348 M p₀, smul_zero, sub_zero] at w456038
    have w475049 := h.w059037 _ _ (P M 0 (a₀ * v - t • v) v356608 (w419095 M v₀ v)) (P M 0 v v356608 isSymm_zero)
    rw [w747348 M v356608, w456038, w445233, e, w059037 M pb p, w059037 M (w133299 pb p) p] at w475049
    simp only [Matrix.zero_mul, zero_smul, sub_zero, add_zero, mul_zero, smul_zero] at w475049
    rw [h.fix _ (w419095 M _ _), inj M] at w475049
    exact ⟨w475049.2.1.symm, w475049.2.2.1.symm⟩
  have a2 : a * a = 0 := w215329 j fun u => by
    rw [Matrix.mul_assoc, Matrix.zero_mul]
    simpa using (D 0 u v356608).2
  obtain rfl : a = 0 := w604243 fun u => by
    have k : a * (a * w236753.v728589 u u - w236753.v728589 u u * a) - (a * w236753.v728589 u u - w236753.v728589 u u * a) * a = 0 := by
      rw [← (D _ 0 (w952811 u u)).1]; noncomm_ring
    have z : w236753.v728589 0 u = 0 := by simp [w236753.v728589]
    rw [w800672 p, mul_add, add_mul, add_sub_add_comm, w800672 p, w800672 p, mulVec_mulVec, a2, zero_mulVec, w547501 u, z] at k
    rw [zero_mulVec]
    exact by_contra fun n => n (w787581 n (by linear_combination (norm := module) (2 : ℚ)⁻¹ • k))
  exact ⟨v', S', e⟩
theorem w966260 : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ σ : w772616 g r ℚ → w599178 r ℚ, ∀ v S, S.IsSymm →
    φ (v602622 0 0 v S) = v602622 0 0 (γ * v) (σ v + S) := by
  obtain ⟨α, hα⟩ : ∃ α : w772616 g r ℚ →ₗ[ℚ] w772616 g r ℚ, ∀ v, ∃ S', φ (v602622 0 0 v 0) = v602622 0 0 (α v) S' :=
    ⟨w165243 ∘ₗ φ ∘ₗ w684269 M, fun v => by
      obtain ⟨v', S', e⟩ := w314287 M j h v
      exact ⟨S', by rw [show (w165243 ∘ₗ φ ∘ₗ w684269 M) v = v' from (congrArg w165243 e).trans w779836]; exact e⟩⟩
  choose σ hα using hα
  have w131897 : ∀ m : w599178 r ℚ, m.IsSymm → ∀ p q, ((α p * m)ᵀ * J (Fin g) ℚ * α q).trace = ((p * m)ᵀ * J (Fin g) ℚ * q).trace :=
    fun m hm p q => by
      have k := h.w059037 _ _ (P M 0 p v356608 isSymm_zero) (P M 0 q v356608 isSymm_zero)
      rw [hα, hα, w747348 M v356608, w747348 M v356608] at k
      simp only [Matrix.zero_mul, zero_smul, sub_zero, mul_zero] at k
      rw [h.fix _ (w419095 M _ _), inj M] at k
      have := v042171 hm (α p) (α q)
      rw [← k.2.2.2, v042171 hm] at this
      linarith
  have w254642 := w131897 1 isSymm_one
  simp only [Matrix.mul_one] at w254642
  have w592866 : Function.Surjective α := LinearMap.surjective_of_injective fun p p' e => v253188 fun q => by rw [← w254642, e, w254642]
  obtain ⟨γ, e⟩ : ∃ γ : v460876 g ℚ, ∀ p, α p = γ * p :=
    ⟨_, v957874 j α fun m hm p => v253188 fun q => by obtain ⟨q, rfl⟩ := w592866 q; rw [w254642, w131897 m hm]⟩
  refine ⟨γ, SymplecticGroup.mem_iff'.2 (transpose_injective (w215329 j fun p => transpose_injective ?_)), σ, fun v S q => ?_⟩
  · rw [transpose_mul, transpose_transpose, transpose_mul _ p, transpose_transpose]
    exact ext_iff_trace_mul_right.2 fun q => by simpa only [e, transpose_mul, Matrix.mul_assoc] using w254642 p q
  · rw [show v602622 0 0 v S = v602622 0 0 v 0 + v602622 0 0 0 S by rw [add M]; simp, map_add, hα, h.fix S q, add M]
    simp [e]
theorem w641148 (M2 : w867821) : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ b S₀, S₀.IsSymm ∧ φ (v599993 g r) = v602622 1 0 b S₀ ∧
    (∀ v, w165243 (φ (v602622 0 0 v 0)) = γ * v) ∧ ∀ A, w155687 A → φ A * v453658 γ b ((2 : ℚ)⁻¹ • S₀) = v453658 γ b ((2 : ℚ)⁻¹ • S₀) * A := by
  obtain ⟨γ, s, σ, N⟩ := w966260 M j h
  have A1 : ∀ {t a v S a' v' S'}, w238469 a → S.IsSymm → w238469 a' → φ (v602622 t a v S) = v602622 t a' v' S' → a' = γ * a * γ⁻¹ :=
    fun {t a v S a' v' S'} p q p' e => by
      have : a' * γ = γ * a := w215329 j fun u => by
        have := h.w059037 _ _ (P M t v p q) (P M 0 u v356608 isSymm_zero)
        rw [e, N _ _ isSymm_zero, w747348 M p, w747348 M p', smul_zero, sub_zero, N _ _ (w419095 M _ _), inj M] at this
        have := this.2.2.1
        rw [Matrix.mul_sub, Matrix.mul_smul, sub_left_inj] at this
        rw [Matrix.mul_assoc, Matrix.mul_assoc, this]
      rw [← this, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  obtain ⟨a₀, b, S₀, p₀, q₀, e₀⟩ := E M j h 1 0 v356608 isSymm_zero
  obtain rfl : a₀ = 0 := by simpa using A1 v356608 isSymm_zero p₀ e₀
  have A2 : ∀ {t a v S a' v' S'}, w238469 a → S.IsSymm → w238469 a' → φ (v602622 t a v S) = v602622 t a' v' S' →
      γ * v = a' * b + v' - t • b ∧ σ v + (2 : ℚ) • S = w601501 v' b + (2 : ℚ) • S' - (2 * t) • S₀ :=
    fun {t a v S a' v' S'} p q p' e => by
      have := h.w059037 _ _ (P M t v p q) (P M 1 0 v356608 isSymm_zero)
      rw [e, e₀, w583709 M p, w583709 M p'] at this
      simp only [Matrix.mul_zero, smul_zero, sub_zero, zero_add, w755547] at this
      rw [N _ _ (q.smul _), inj M] at this
      exact this.2.2
  refine ⟨γ, s, b, S₀, q₀, e₀, fun v => by rw [N _ _ isSymm_zero, w779836], fun A w191004 => ?_⟩
  obtain ⟨t, a, v, S, p, q, rfl⟩ := (v477196 M).1 w191004
  obtain ⟨a', v', S', p', -, e⟩ := E M j h t v p q
  have w450000 := (A2 v356608 isSymm_zero v356608 (N v 0 isSymm_zero)).2
  obtain ⟨w456038, w475049⟩ := A2 p q p' e
  rw [e, (((M2 g r).1 ℚ).2.2 γ s b _).2.2 t a v S p, ← A1 p q p' e]
  generalize γ * v = x at w450000 w456038 w475049 ⊢
  generalize a' * b = z at w456038 ⊢
  obtain rfl : v' = x - z + t • b := by rw [w456038]; abel
  congr 2
  simp only [w601501, transpose_add, transpose_sub, transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul] at w450000 w475049 ⊢
  linear_combination (norm := module) (-(2 : ℚ)⁻¹) • w475049 + (-(2 : ℚ)⁻¹) • w450000
end
end w175273.v074069.w574571
