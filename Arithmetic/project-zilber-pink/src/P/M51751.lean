import P.M83225

set_option autoImplicit false
noncomputable section
namespace w581521.N.w593959
open Matrix Complex Filter Topology w581521.w063846 w174642.B w581521.N.w019269
variable {D : w063846}

theorem w370179 {y : w295602 D.n ℝ} (h : y ∈ D.X) {ξ : w295602 D.n ℂ} (e : D.pm y *ᵥ ξ = ξ) :
    D.e2 ξ * D.pm y = D.pm y ∧ D.e2 ξ *ᵥ v337716 y = v337716 y + I • ξ := by
  have a : ad D.L ℂ ξ * D.pm y = 0 := w626825 (w778835 h) e
  have b : ad D.L ℂ ξ *ᵥ v337716 y = I • ξ := by rw [w605519, w466634 (w778835 h) e, neg_smul, neg_neg]
  constructor
  · rw [e2, add_mul, add_mul, one_mul, smul_mul_assoc, pow_two, mul_assoc, a, mul_zero, smul_zero, add_zero, add_zero]
  · rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, w567354, smul_zero,
      smul_zero, add_zero]

variable (y₀ y₁ : w295602 D.n ℝ)
def v674267 (g : w427199 D.n ℂ) : w427199 D.n ℂ := (w825663 D.L ℂ)⁻¹ * gᵀ * w825663 D.L ℂ
def M (g : w427199 D.n ℂ) : w427199 D.n ℂ := D.pm y₁ * v674267 g * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)
def Φ (g : w427199 D.n ℂ) : w295602 D.n ℂ := I • ((M y₀ y₁ g)⁻¹ *ᵥ ((D.pm y₁ * v674267 g) *ᵥ v337716 y₀))
theorem w492569 : (w825663 D.L ℂ)⁻¹ * w825663 D.L ℂ = 1 := nonsing_inv_mul _ (w084195 (R := ℂ) D.mem).isUnit
theorem v154339 : v674267 (1 : w427199 D.n ℂ) = 1 := by rw [v674267, transpose_one, mul_one, w492569]
theorem v579514 {g : w427199 D.n ℂ} (a : v298013 D g) : g * v674267 g = 1 := mul_eq_one_comm.1 (by
  rw [v674267, mul_assoc, mul_assoc, ← mul_assoc gᵀ, w617032 a, w492569])
theorem ht (t : ℂ) (Z : w295602 D.n ℂ) : v674267 (1 + t • ad D.L ℂ Z) = 1 - t • ad D.L ℂ Z := by
  rw [v674267, transpose_add, transpose_one, transpose_smul, mul_assoc, add_mul, one_mul, smul_mul_assoc,
    eq_neg_of_add_eq_zero_left (w650301 Z), mul_add, mul_smul_comm, mul_neg, ← mul_assoc, w492569, one_mul, smul_neg,
    sub_eq_add_neg]
theorem w877789 (x : w523590 D.n) : w508730 (w356276 x) fun g : w523590 D.n => D.pm y₁ * v674267 g :=
  (w508730.const _).mul (((w508730.const _).mul (w508730.v159054 (A := fun g : w523590 D.n => g) fun i j =>
    w174642.w247140.w536605 (Φ := fun g : w523590 D.n => g) analyticAt_id i j)).mul (w508730.const _))
theorem w243174 (x : w523590 D.n) : w508730 (w356276 x) fun g : w523590 D.n => M y₀ y₁ g := ((w877789 y₁ x).mul (w508730.const _)).add (w508730.const _)
variable {y₀ y₁}
theorem w466947 {x : w523590 D.n} (d : (M y₀ y₁ x).det ≠ 0) : w508730 (w356276 x) fun g : w523590 D.n => (M y₀ y₁ g)⁻¹ :=
  fun i j => w174642.w247140.w498219 (F := fun g : w523590 D.n => M y₀ y₁ g) (w243174 y₀ y₁ x) d i j
theorem w079063 {x : w523590 D.n} (d : (M y₀ y₁ x).det ≠ 0) : AnalyticAt ℂ (E := w523590 D.n) (Φ y₀ y₁) x :=
  w402188.1 (((w466947 d).v481252 ((w877789 y₁ x).v481252 (w863079.const _))).smul I)

variable (h₀ : y₀ ∈ D.X)
include h₀
theorem w064955 : M y₀ y₀ 1 = 1 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := w638569 (w778835 h₀)
  rw [M, v154339]
  linear_combination (norm := noncomm_ring) s₀ + s₀
theorem w567454 (t : ℂ) (Z : w295602 D.n ℂ) :
    Φ y₀ y₀ (1 + t • ad D.L ℂ Z) = 0 + t • (M y₀ y₀ (1 + t • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z := by
  have p : D.pm y₀ * ad D.L ℂ (v337716 y₀) = -I • D.pm y₀ := w700150 (w778835 h₀)
  have p' : D.pm y₀ *ᵥ v337716 y₀ = 0 := w122675 (w567354 _)
  have := I_mul_I
  rw [Φ, ht, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, w605519 Z, mulVec_sub, p', mulVec_smul, mulVec_neg,
    mulVec_mulVec Z, p, smul_mulVec, zero_sub, smul_neg, neg_neg, mulVec_smul, mulVec_smul]
  match_scalars
  grind
theorem w976041 (Z : w295602 D.n ℂ) : fderiv ℂ (E := w523590 D.n) (Φ y₀ y₀) (1 : w427199 D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z := by
  have d : (M y₀ y₀ 1).det ≠ 0 := by rw [w064955 h₀, det_one]; exact one_ne_zero
  have l : ∀ A B : w523590 D.n, (M y₀ y₀ A).det ≠ 0 →
      DifferentiableAt ℂ (fun t : ℂ => (M y₀ y₀ (A + t • B))⁻¹ *ᵥ D.pm y₀ *ᵥ Z) 0 := fun A B d =>
    DifferentiableAt.comp 0 (g := fun g : w523590 D.n => (M y₀ y₀ g)⁻¹ *ᵥ D.pm y₀ *ᵥ Z) (f := fun t : ℂ => A + t • B) (by
      rw [zero_smul, add_zero]
      exact (w402188.1 ((w466947 d).v481252 (w863079.const _))).differentiableAt) (by fun_prop)
  refine (v460242 (w079063 d).differentiableAt (l (1 : w427199 D.n ℂ) (ad D.L ℂ Z) d) fun t => w567454 h₀ t Z).trans ?_
  change (M y₀ y₀ (1 + (0 : ℂ) • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z = _
  rw [zero_smul, add_zero, w064955 h₀, inv_one, one_mulVec]
theorem v233583 (h₁ : y₁ ∈ D.X) {g : w427199 D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) :
    D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g ∧ D.pm y₁ *ᵥ v674267 g *ᵥ (v337716 y₀ + I • Φ y₀ y₁ g) = 0 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := w638569 (w778835 h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := w638569 (w778835 h₁)
  have e : M y₀ y₁ g *ᵥ Φ y₀ y₁ g = I • D.pm y₁ *ᵥ v674267 g *ᵥ v337716 y₀ := by
    rw [Φ, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, mulVec_mulVec]
  have c : M y₀ y₁ g * D.pm y₀ = D.pm y₁ * M y₀ y₁ g := by
    rw [M]
    linear_combination (norm := noncomm_ring) (D.pm y₁ * v674267 g - (1 - D.pm y₁)) * s₀ - s₁ * (v674267 g * D.pm y₀ - (1 - D.pm y₀))
  have a : D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d (by
    rw [mulVec_sub, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, s₁, sub_self]))
  refine ⟨a, ?_⟩
  rw [M, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y₀), a, one_mulVec, sub_self,
    mulVec_zero, add_zero] at e
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
theorem v481252 (w109143 : w781405) (h₁ : y₁ ∈ D.X) {g : w427199 D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) (a : v298013 D g) {y : w295602 D.n ℝ}
    (t : D.w062698 (Φ y₀ y₁ g) y₀ y) : w165337 D g y₁ y := by
  obtain ⟨w456038, w475049⟩ := v233583 h₀ h₁ d
  obtain ⟨m1, w066881⟩ := w370179 h₀ w456038
  obtain ⟨-, n, -, c⟩ := (w109143 D).2.2 y₀ h₀
  have b := w165106 (v449048 a (v579514 a)) ((w109143 D).1 _ (n _ w456038))
  refine ((c _ _ b (w601178 h₀ h₁ b (by rw [mul_assoc, mul_assoc, m1, ← mul_assoc]; exact d)
    (by rwa [← mulVec_mulVec, w066881]))).2.1 g y a).2 ?_
  rw [← mul_assoc, v579514 a, one_mul]
  exact t

omit h₀
theorem w059429 : w164586 := fun ch w109143 D y₀ h₀ y₁ h₁ => by
  obtain ⟨-, -, d1, op⟩ := ((ch D).1 y₀ h₀).2 y₁ h₁
  have d : (M y₀ y₁ 1).det ≠ 0 := by rwa [M, v154339, mul_one]
  refine ⟨Φ y₀ y₁, w079063 d, fun Z e => e ▸ w976041 h₀ Z, fun O hO => ?_⟩
  have ev : ∀ᶠ g in 𝓝 (1 : w427199 D.n ℂ), (M y₀ y₁ g).det ≠ 0 :=
    (w174642.w247140.w980181 (F := fun g : w523590 D.n => M y₀ y₁ g) (w243174 y₀ y₁ (1 : w427199 D.n ℂ))).continuousAt.eventually_ne d
  have e1 : Φ y₀ y₁ 1 = D.co y₀ y₁ := by rw [Φ, M, v154339, mul_one, co]
  have T : Tendsto (Φ y₀ y₁) (𝓝 1) (𝓝[{ξ | D.pm y₀ *ᵥ ξ = ξ}] D.co y₀ y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← e1]; exact (w079063 d).continuousAt, ev.mono fun g d => (v233583 h₀ h₁ d).1⟩
  filter_upwards [ev, T (op _ (inter_mem hO self_mem_nhdsWithin))] with g d m a
  obtain ⟨y, ⟨o, hy⟩, e⟩ := m
  exact ⟨y, o, v481252 h₀ w109143 h₁ d a (e ▸ (((ch D).1 y₀ h₀).2 y hy).2.1), e⟩

end w581521.N.w593959
