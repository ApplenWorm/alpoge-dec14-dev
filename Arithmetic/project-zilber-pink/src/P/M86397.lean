import P.M98117
import P.M33622

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
variable {n l p N M : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : w427199 n A} {Z : w295602 n A} {φ : A →+* A}

theorem w524127 {Q : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop}
    (h : ∀ p n l (H : w555103 n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → w161820 H μ A) → Q p H μ Λ c) : w280016 Q :=
  fun n l H s => (v392561 s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
theorem v511422 (h : w590302 p A) : (p : A) ∈ Ideal.jacobson ⊥ :=
  have := h.2
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem w374736 (M : w427199 n A) (N : ℕ) : (M.map (φ ^ N : A →+* A)).map φ = M.map (φ ^ (N + 1) : A →+* A) := by
  rw [pow_succ']; rfl
theorem w755115 (h : w697109 φ G G' c) (N : ℕ) : w072818 φ G' N * c = c.map (φ ^ N : A →+* A) * w072818 φ G N := by
  induction N with
  | zero => exact (one_mul c).trans (mul_one c).symm
  | succ N ih => rw [w072818, w072818, mul_assoc, h, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, w374736, mul_assoc]
theorem w522480 (N : ℕ) : w072818 φ G (N + 1) = G.map (φ ^ N : A →+* A) * w072818 φ G N := by
  induction N with
  | zero => exact ((congrArg (· * G) (Matrix.map_one _ (map_zero φ) (map_one φ))).trans (one_mul G)).trans (mul_one G).symm
  | succ N ih => rw [← w374736]; exact (congrArg (·.map φ * G) ih).trans ((congrArg (· * G) Matrix.map_mul).trans (mul_assoc _ _ _))
theorem w040872 {G'' c' : w427199 n A} (a : w697109 φ G G' c) (b : w697109 φ G' G'' c') : w697109 φ G G'' (c' * c) := by
  rw [w697109, ← mul_assoc, b, mul_assoc, a, Matrix.map_mul, mul_assoc]
theorem w665366 (a : w697109 φ G G' c) (u : IsUnit c.det) : w697109 φ G' G c⁻¹ := by
  rw [w697109, ← mul_nonsing_inv_cancel_right c G' u, a, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem w796729 {ψ : B →+* B} (a : w697109 φ G G' c) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : w697109 ψ (G.map τ) (G'.map τ) (c.map τ) := by
  rw [w697109, ← Matrix.map_mul, a, Matrix.map_mul]
  exact congrArg (· * _) (Matrix.ext fun i j => (DFunLike.congr_fun e _).symm)
theorem w215020 (a : w102026 p H μ Λ G) (τ : A →+* B) : w102026 p H μ Λ (G.map τ) :=
  let ⟨_, a, e⟩ := a; ⟨_, w179757 a τ, by rw [e, Matrix.map_mul, w449680]⟩
theorem w262505 (a : w938593 p H Λ N Γ) (b : w938593 p H Λ M Γ') : w938593 p H Λ (N + M) (Γ * Γ') := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  obtain ⟨w747348, ⟨v, w583709⟩, w462446⟩ := b
  refine ⟨fun x => ?_, ⟨v * u, ?_⟩, w467740.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a3 w462446 fun _ s _ t => Λ.add_mem s t⟩
  · rw [pow_add, mul_smul, mul_assoc, ← mul_smul_comm, w747348, ← mul_assoc, ← smul_mul_assoc, a1, mulVec_mulVec, mul_assoc]
  · rw [mul_assoc, ← mul_assoc Γ', w583709, smul_mul_assoc, one_mul, mul_smul_comm, a2, smul_smul, ← pow_add, mul_add, add_comm]
theorem w049925 (a : w938593 p H Λ N Γ) (τ : A →+* B) : w938593 p H Λ N (Γ.map τ) := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  refine ⟨fun x => by simpa using w030529 τ a1 x, ⟨u.map τ, ?_⟩, w467740.map (H := H) (S := Λ) a3 τ⟩
  rw [← Matrix.map_mul, a2]
  ext i j
  simp [one_apply, apply_ite τ]
theorem w275190 (a : w231902 H Λ g) : w938593 p H Λ 0 g :=
  ⟨fun x => by rw [pow_zero, one_smul, a.1.2], ⟨g⁻¹, by rw [mul_nonsing_inv _ (w433939 a), pow_zero, one_smul]⟩, a.2⟩
theorem w175277 (a : w231902 H Λ g) (b : w938593 p H Λ N Γ) (d : w231902 H Λ g') : w938593 p H Λ N (g * Γ * g') := by
  simpa using w262505 (w262505 (w275190 a) b) (w275190 (p := p) d)
theorem w499337 (r : IsRegular (p : A)) (a : w938593 p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨u, e⟩ := a.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem v040221 (l : Lift p φ) (r : w351772 p A) {a : A} (h : (p : A) ∣ φ a) : (p : A) ∣ a :=
  r a ((dvd_sub_right h).1 (Ideal.mem_span_singleton.1 (l a)))
theorem w037702 (w603763 : w300258) (hp : p.Prime) {m : ℕ} {ψ : w413510 m A →+* w413510 m A} (w : w090729 p φ ψ) :
    MvPowerSeries.constantCoeff.comp ψ = φ.comp MvPowerSeries.constantCoeff :=
  ((w603763 p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique
    ⟨RingHom.ext fun a => congrArg MvPowerSeries.constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
    ⟨rfl, fun i => by simp⟩

end w581521.w380013.w559729
