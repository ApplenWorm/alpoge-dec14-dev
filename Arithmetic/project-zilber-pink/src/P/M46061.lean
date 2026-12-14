import P.M21500
import P.M59510

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.v074069
open Matrix Complex w581521 w581521.L w175273.S Set
open w810138 (v460876 w238469 w499241 w040329 v804937 w300491)
open w228282 (v602622 w601501 v453658 w769232 v708981 w982834 v918804 w340883 w833695 w819929 w867821 w907858 w781981 w772616 w599178)
open NormedSpace (exp)
variable {n g r : ℕ} {𝔲 : w228282.Sub r} {D : w194980 n} {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} {τ τ₀ : w300491 g} {x y y₀ v t : w295602 n ℝ} {s μ μ₀ : w295602 n ℂ}
  {T T₀ : w300491 (g + r)} {γ γ' : v460876 g ℝ} {p p' : v460876 (g + r) ℝ} {a a' : w427199 n ℝ} {b : w772616 g r ℝ} {c : w599178 r ℝ}

theorem w005396 (l : v804937) (h : τ ∈ w499241 g) (m : γ ∈ symplecticGroup (Fin g) ℝ) (e : γ * γ' = 1) : ∃ τ' ∈ w499241 g, w040329 τ' = γ * w040329 τ * γ' := by
  obtain ⟨w838305, -, w555256, -⟩ := (l g).1 τ h
  have e' := mul_eq_one_comm.1 e
  have q := SymplecticGroup.mem_iff'.1 m
  have w368920 := congrArg transpose e
  rw [transpose_mul, transpose_one] at w368920
  refine w588369 (by linear_combination (norm := noncomm_ring) γ * w040329 τ * e' * w040329 τ * γ' + γ * w838305 * γ' - e) ?_
  convert w555256.conjTranspose_mul_mul_same (B := γ') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e')) using 1
  rw [conjTranspose_eq_transpose_of_trivial, w810138.w814766]
  linear_combination (norm := noncomm_ring) w368920 * J (Fin g) ℝ * γ * w040329 τ * γ' - γ'ᵀ * q * w040329 τ * γ'
open scoped Matrix.Norms.Operator in
theorem w329517 {L : w148367 n} (π : w295602 n ℝ →ₗ[ℝ] v460876 g ℝ) (h : ∀ x y, π (ad L ℝ x *ᵥ y) = π x * π y - π y * π x) {Y : w295602 n ℝ}
    (s : w238469 (π Y)) (y : w295602 n ℝ) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ π (exp (ad L ℝ Y) *ᵥ y) = γ * π y * γ' := by
  have i : exp (-π Y) * exp (π Y) = 1 := w035104 ℝ (π Y)
  have i' := mul_eq_one_comm.1 i
  have : exp (-π Y) * π (exp ((1 : ℝ) • ad L ℝ Y) *ᵥ y) * exp (π Y) = π (exp ((0 : ℝ) • ad L ℝ Y) *ᵥ y) :=
    w064944 (𝕂 := ℝ) (π Y) (φ := fun t => π (exp (t • ad L ℝ Y) *ᵥ y)) fun t =>
    ((LinearMap.toContinuousLinearMap (π ∘ₗ (mulVecBilin ℝ ℝ).flip y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (ad L ℝ Y) t)).congr_deriv ((congrArg π (mulVec_mulVec y (ad L ℝ Y) (exp (t • ad L ℝ Y))).symm).trans (h Y _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  refine ⟨exp (π Y), SymplecticGroup.mem_iff'.2 ?_, _, i', by rw [← this, ← mul_assoc, ← mul_assoc, i', one_mul, mul_assoc, i', mul_one]⟩
  have c : SemiconjBy (J (Fin g) ℝ) (-π Y) (π Y)ᵀ := (mul_neg _ _).trans (eq_neg_of_add_eq_zero_left s).symm
  have c' : J (Fin g) ℝ * exp (-π Y) = (exp (π Y))ᵀ * J (Fin g) ℝ := c.exp_right.eq.trans (congrArg (· * _) (Matrix.exp_transpose _))
  rw [← c', mul_assoc, i, mul_one]
theorem w592280 : IsPreconnected (w499241 g) := Convex.isPreconnected (convex_iff_forall_pos.2 fun A a B b s t hs ht _ =>
  ⟨(a.1.smul s).add (b.1.smul t), by convert (a.2.smul hs).add (b.2.smul ht) using 1; ext; simp⟩)
variable (ρ) in
def v361912 : w295602 n ℝ →ₗ[ℝ] v460876 g ℝ where
  toFun x := w769232 (v857391 ρ ℝ x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
theorem w052399 (x : w295602 n ℝ) : v857391 ρ ℂ (v337716 x) = (v857391 ρ ℝ x).map ofRealHom := (w543474 ofRealHom x).symm
theorem w812285 (x : w295602 n ℂ) : v857391 ρ ℝ (imLm ∘ x) = (v857391 ρ ℂ x).map im := by ext; simp [w545415, w246276, Matrix.sum_apply]
theorem w691908.mul (h : w691908 ρ ℝ p a) (h' : w691908 ρ ℝ p' a') : w691908 ρ ℝ (p * p') (a * a') :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2.1, h.2.1], fun x => by
    rw [← mulVec_mulVec, ← mul_assoc, h.2.2, mul_assoc, h'.2.2, mul_assoc]⟩
theorem w691908.v791575 (h : w691908 ρ ℝ p a) : IsUnit p := (isUnit_iff_isUnit_det p).2 (SymplecticGroup.symplectic_det h.1)
def v405338 (D : w194980 n) (ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ) (T : w300491 (g + r)) (μ : w295602 n ℂ) : Prop := ∃ y v s, w844017 ρ (v918804 T) y ∧
  v857391 ρ ℝ v = v602622 0 0 (w340883 T) 0 ∧ v857391 ρ ℂ s = v602622 0 0 0 (w833695 T) ∧ μ = w539019 D y v s
namespace w497977
variable (P : w497977 𝔲 D ρ) (M : w819929) (l : v804937)
include P
theorem v584265 (h : w691908 ρ ℝ p a) (h' : w691908 ρ ℝ p a') : a = a' :=
  w231635 fun x => P.w555403 (h.v791575.mul_left_injective ((h.2.2 x).trans (h'.2.2 x).symm))
theorem v080706 (h : w691908 ρ ℝ p a) : w954675 D.L a := fun x => w231635 fun y => P.w555403 (h.v791575.mul_left_injective (by
  simp only [← mulVec_mulVec, P.w743970, sub_mul, mul_assoc, h.2.2, mul_sub]
  simp only [← mul_assoc, h.2.2]))
include M
theorem w905485 (x y : w295602 n ℝ) : v361912 ρ (ad D.L ℝ x *ᵥ y) = v361912 ρ x * v361912 ρ y - v361912 ρ y * v361912 ρ x := by
  obtain ⟨_, _, _, _, -, -, e⟩ := P.ex M x
  obtain ⟨_, _, _, _, -, -, e'⟩ := P.ex M y
  simp only [v361912, LinearMap.coe_mk, AddHom.coe_mk, P.w252014 M e e', e, e', w761812 M]
theorem w595534 (h : v229830 D y) (q : τ ∈ w499241 g) (e : v361912 ρ y = (2 : ℝ)⁻¹ • w040329 τ) : w844017 ρ τ y := by
  obtain ⟨c, a, u⟩ := (P.w586492 M).1 h.1
  obtain ⟨z, w⟩ := P.w069986 M (0 : ℝ) w728920 0 isSymm_one
  have := P.w252014 M u w
  rw [h.2.2.2 z ((P.v113116 M).2 ⟨_, w⟩), map_zero, ← w315849 M, w108492 M] at this
  exact ⟨q, u.trans ((w108492 M).2 ⟨or_iff_not_imp_left.2 fun w575353 => by
    simpa [w601501] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero w575353⟩) ⟨0, Nat.pos_of_ne_zero w575353⟩,
      (w761812 M).symm.trans ((congrArg w769232 u).symm.trans e), rfl, rfl⟩)⟩
theorem w296515 {S : w300491 r} (e : v857391 ρ ℂ s = v602622 0 0 0 S) : v857391 ρ ℝ (imLm ∘ s) = v602622 0 0 0 (S.map im) := by
  obtain ⟨S', q⟩ := (P.v113116 M).1 (w846690 imLm ((P.v113116 M).2 ⟨_, e⟩))
  rw [q, show S' = S.map im from Matrix.ext fun i j => by rw [← w199592 (c := 0) (a := (0 : v460876 g ℝ)) (v := 0) (S := S'), ← q, w812285, e, map_apply, w199592, map_apply]]
include l
theorem w002656 (h : τ ∈ w499241 g) : ∃ y, w844017 ρ τ y := (P.w069986 M 0 (by
  rw [w238469, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ((l g).1 τ h).2.1, smul_zero]) 0 isSymm_zero).imp fun _ e => ⟨h, e⟩
theorem conj (h₀ : w844017 ρ τ₀ y₀) (m : y ∈ w686899 D y₀) :
    ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ v361912 ρ y = (2 : ℝ)⁻¹ • (γ * w040329 τ₀ * γ') := by
  obtain ⟨Y, -, -, rfl⟩ := w688422 (P.v451400 M l h₀) m
  obtain ⟨_, _, _, _, s, -, e⟩ := P.ex M Y
  obtain ⟨γ, u, γ', v, w⟩ := w329517 (v361912 ρ) (P.w905485 M) (Y := Y) (((congrArg w769232 e).trans (w761812 M)).symm ▸ s :) y₀
  exact ⟨γ, u, γ', v, by rw [w, show v361912 ρ y₀ = _ from (congrArg w769232 h₀.2).trans (w761812 M), mul_smul_comm, smul_mul_assoc]⟩
theorem v879687 (h₀ : w844017 ρ τ₀ y₀) : y ∈ w686899 D y₀ ↔ ∃ τ, w844017 ρ τ y := by
  refine ⟨fun m => ?_, fun ⟨τ, h⟩ => ?_⟩
  · obtain ⟨γ, u, γ', v, w⟩ := P.conj M l h₀ m
    obtain ⟨τ, q, e⟩ := w005396 l h₀.1 u v
    exact ⟨τ, P.w595534 M (w686899.v451400 m) q (e ▸ w)⟩
  obtain ⟨Λ, k⟩ := (v857391 ρ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.w555403)
  let E : v460876 g ℝ →ₗ[ℝ] v460876 (g + r) ℝ := ⟨⟨fun a => v602622 0 a 0 0, fun _ _ => by simp [w659188 M]⟩, fun _ _ => by simp [w651891 M]⟩
  have f : ∀ {τ y}, w844017 ρ τ y → (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • w040329 τ) = y := fun h => (congrArg Λ h.2.symm).trans (LinearMap.congr_fun k _)
  refine (w592280.image (fun τ => (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • w040329 τ)) ((Λ ∘ₗ E).continuous_of_finiteDimensional.comp_continuousOn
    ((l g).2.2.1.const_smul (2 : ℝ)⁻¹))).subset_connectedComponentIn ⟨τ₀, h₀.1, f h₀⟩ ?_ ⟨τ, h.1, f h⟩
  rintro _ ⟨τ, q, rfl⟩
  obtain ⟨y, h⟩ := P.w002656 M l q
  exact (congrArg (v229830 D) (f h)).mpr (P.v451400 M l h)
variable (w654583 : w907858) (w882884 : w781981)
include w882884
theorem v233583 (q : T ∈ w982834 g r) (h : v405338 D ρ T μ) : w588642 ρ T μ := by
  obtain ⟨y, v, s, h, ev, w410163, rfl⟩ := h
  have w626790 : v857391 ρ ℂ (v337716 y) = v602622 0 ((2 : ℂ)⁻¹ • v708981 (w040329 (v918804 T))) 0 0 := by
    rw [w052399, h.2, w728194, w108492 M]; exact ⟨by simp, by ext; simp [v708981], by simp, by simp⟩
  have w012213 : v857391 ρ ℂ (v337716 v) = v602622 0 0 (v708981 (w340883 T)) 0 := by rw [w052399, ev, w728194, w108492 M]; exact ⟨by simp, by simp, rfl, by simp⟩
  have w747348 := P.w252014 M w626790 w012213
  refine ⟨q, ?_⟩
  rw [(w882884 g r T q).2.2.1, w950353 (P.v451400 M l h) ((P.v321794 M).2 ⟨_, ev⟩) ((P.v113116 M).2 ⟨_, w410163⟩), m₀, sub_eq_add_neg (_ • v337716 y),
    show v708981 (w601501 _ _) = w601501 (v708981 _) (v708981 _) from w448506 ofRealHom _ _, w203413]
  simp only [map_add, map_neg, map_smul, P.w252014 M w012213 w747348, w747348, w626790, w012213, w410163, P.w641249 M, w651891 M, w891512 M, w659188 M, w108492 M]
  simp only [w601501, Matrix.smul_mul, Matrix.mul_smul, transpose_smul, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, smul_zero,
    zero_smul, sub_zero, add_zero, zero_add, neg_zero, mul_zero, sub_self]
  refine ⟨.inr (by ring), ?_, ?_, ?_⟩ <;> match_scalars <;> ring_nf <;> norm_num [I_sq]
include w654583
theorem co (h : w588642 ρ T μ) : v405338 D ρ T μ := by
  obtain ⟨y, a⟩ := P.w002656 M l h.1.2
  obtain ⟨v, b⟩ := P.w069986 M (0 : ℝ) w728920 (w340883 T) isSymm_zero
  obtain ⟨s, c⟩ := P.w069986 M (0 : ℂ) w728920 0 ((w654583 g r).1 T h.1).2.1
  exact ⟨y, v, s, a, b, c, P.w555403 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    (h.2.symm.trans (P.v233583 M l w882884 h.1 ⟨y, v, s, a, b, c, rfl⟩).2))⟩
theorem w715738 (h₀ : w588642 ρ T₀ μ₀) : μ₀ ∈ w715738 D ∧ ∀ μ, μ ∈ v202846 D μ₀ ↔ ∃ T, w588642 ρ T μ := by
  obtain ⟨y₀, v₀, s₀, h, w573381, hs, rfl⟩ := P.co M l w654583 w882884 h₀
  have u := (P.v321794 M).2 ⟨_, w573381⟩
  have w := (P.v113116 M).2 ⟨_, hs⟩
  refine ⟨⟨_, _, _, P.v451400 M l h, u, w, rfl⟩, fun μ => (w176196 (P.v451400 M l h) u w).trans ⟨?_, fun ⟨T, q⟩ => ?_⟩⟩
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    obtain ⟨τ, a⟩ := (P.v879687 M l h).1 a
    obtain ⟨V, b⟩ := (P.v321794 M).1 b
    obtain ⟨S, c⟩ := (P.v113116 M).1 c
    obtain ⟨q, e1, e2, w694113, -⟩ := (w654583 g r).2.1 τ a.1 V S (P.v657442 M c).2
    exact ⟨_, P.v233583 M l w882884 q ⟨y, v, s, by rwa [e1], by rwa [e2], by rwa [w694113], rfl⟩⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := P.co M l w654583 w882884 q
    exact ⟨y, (P.v879687 M l h).2 ⟨_, a⟩, v, (P.v321794 M).2 ⟨_, b⟩, s, (P.v113116 M).2 ⟨_, c⟩, rfl⟩
end w497977
theorem w715738 (A : w481439) : w188430 := fun _ _ _ _ _ _ _ _ P h => P.w715738 A.l.w057649 A.G.f.w079153 A.l.w176739 A.l.w751528 h
end w175273.v074069
