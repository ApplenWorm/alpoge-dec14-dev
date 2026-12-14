import P.M22530

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.S
open Matrix Complex w581521 w581521.L Set
open w228282 (v708981)
variable {n m k : ℕ} {D : w194980 n} {y y₀ v : w295602 n ℝ} {s u ξ ν μ : w295602 n ℂ}

theorem w873203 {M N : w427199 n ℝ} (h : ∀ u ∈ G D ℝ k, M *ᵥ u = N *ᵥ u) (q : u ∈ G D ℂ k) : v708981 M *ᵥ u = v708981 N *ᵥ u := by
  rw [w995578 u, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, w344000, w344000, w344000, w344000, h _ (w846690 _ q), h _ (w846690 _ q)]
theorem w325211 (h : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ u = 0) : u = 0 := by rw [w995578 u, h, h, w041534]; simp
theorem w031915 (q : u ∈ G D ℂ k) : ad D.L ℂ (m₀ D y) *ᵥ u = -I • ad D.L ℂ (v337716 y) *ᵥ u - ((2 : ℂ)⁻¹ * k) • u := by
  rw [m₀, w550753, w758509, w758509, sub_mulVec, smul_mulVec, smul_mulVec, ← W, w306240.1 q, smul_smul]
theorem w719490 {x : w295602 n ℂ} (h : x ∈ G D ℂ 0) (e : ad D.L ℂ x *ᵥ ξ = -ξ) : ad D.L ℂ x *ᵥ v132881 D ℂ *ᵥ ξ = -(v132881 D ℂ *ᵥ ξ) ∧
    ad D.L ℂ x *ᵥ w047994 D ℂ *ᵥ ξ = -(w047994 D ℂ *ᵥ ξ) := by
  have := w162415 (D := D) x ξ
  simp only [e, w899749 h, w611040, zero_mulVec, add_zero, mulVec_neg] at this
  exact ⟨this.1.symm, this.2.1.symm⟩
theorem w964515 (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ξ = -ξ) :
    ad D.L ℂ ξ * w804872 (ad D.L ℂ μ) = 0 ∧ ad D.L ℂ ξ ^ 3 = 0 :=
  (v388482 c (by rw [← w343292, e, w846479])).imp_right And.right
theorem w145241 (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ν = ν) : w804872 (ad D.L ℂ μ) * ad D.L ℂ ν = 0 := by
  have k := w343292 (L := D.L) μ ν
  rw [e] at k
  have := (v388482 (H := -ad D.L ℂ μ) (W := ad D.L ℂ ν) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.1
  rwa [w415392, neg_mul_neg, neg_add_eq_sub] at this
theorem w934462 (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : w954675 D.L (e2 D s * e2 D (v337716 v)) ∧
    e2 D s * e2 D (v337716 v) * (e2 D (-v337716 v) * e2 D (-s)) = 1 ∧ w539019 D y v s = (e2 D s * e2 D (v337716 v)) *ᵥ m₀ D y :=
  have a := w461977 (w420133 hs)
  have b := w461977 (w420133 (v801397 w573381))
  ⟨a.1.mul b.1, by rw [mul_assoc, ← mul_assoc (e2 D (v337716 v)), b.2, one_mul, a.2], by rw [w297740, w860873 hs, mulVec_mulVec]⟩
section
variable (h : v229830 D y)
include h
theorem w338475 : m₀ D y ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (v801397 (k := 0) h.1)) (Submodule.smul_mem _ _ w579066)
theorem v452230 (q : u ∈ G D ℂ 1) : ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ (m₀ D y) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  have := w873203 (M := ad D.L ℝ y * ad D.L ℝ y) (N := (-4⁻¹ : ℝ) • 1) (fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two] at this
    rw [smul_mulVec, one_mulVec]; linear_combination (norm := module) (4⁻¹ : ℝ) • this) q
  rw [w203413, w843244, ← mulVec_mulVec, show v708981 ((-4⁻¹ : ℝ) • 1 : w427199 n ℝ) = (-4⁻¹ : ℂ) • 1 by
    ext i j; by_cases e : i = j <;> simp [v708981, e], smul_mulVec, one_mulVec] at this
  rw [w031915 (w340815 (w338475 h) q), w031915 q, mulVec_sub, mulVec_smul, mulVec_smul, this]
  match_scalars <;> ring_nf
  rw [I_sq]; norm_num
theorem v799816 (q : u ∈ G D ℂ 2) : ad D.L ℂ (m₀ D y) *ᵥ u = -u := by rw [w031915 q, w454538 (w851052 h) _ q, w991797 h]; simp
theorem w701744 : ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) = ad D.L ℂ (m₀ D y) := w231635 fun u => by
  have a := v801397 (k := 0) h.1
  have := w873203 (M := ad D.L ℝ y * (ad D.L ℝ y * ad D.L ℝ y)) (N := ad D.L ℝ (-y)) (fun v m => by
    rw [← pow_three, (h.2.1 v m).1, w846479, neg_mulVec]) (v674970 u)
  rw [w203413, w203413, w843244, w843244, w669223, w846479, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  rw [← v989340 (D := D) u]
  simp only [← mulVec_mulVec, mulVec_add, v452230 h (v881710 u), v799816 h (w066881 u), mulVec_neg, neg_neg, w031915 (v674970 u), w031915 (w340815 a (v674970 u)),
    w031915 (w340815 a (w340815 a (v674970 u))), mulVec_smul, this, Nat.cast_zero, mul_zero, zero_smul, sub_zero]
  match_scalars <;> simp
theorem w528627 (q : u ∈ G D ℂ 1) : w804872 (ad D.L ℂ (m₀ D y)) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  rw [w804872, smul_mulVec, sub_mulVec, ← mulVec_mulVec, v452230 h q]; module
theorem w110952 (q : v ∈ G D ℝ 1) : ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ v337716 v) = v := by
  rw [w031915 (v801397 q), w867569]; funext i; simp [v337716]
end
theorem w069397 (h : μ ∈ w715738 D) : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ := by
  obtain ⟨y, v, s, h, w573381, hs, rfl⟩ := h
  obtain ⟨a, b, c⟩ := w934462 (y := y) w573381 hs
  have b' := mul_eq_one_comm.1 b
  have := w701744 h
  rw [← w539019, c, a.w819044 b]
  generalize e2 D s * e2 D (v337716 v) = g, e2 D (-v337716 v) * e2 D (-s) = g', ad D.L ℂ (m₀ D y) = M at *
  linear_combination (norm := noncomm_ring) g * this * g' + g * M * b' * M * g' * g * M * g' + g * M * M * b' * M * g'
def w062698 (D : w194980 n) (μ₀ ξ μ : w295602 n ℂ) : Prop := ad D.L ℂ μ *ᵥ (μ - (μ₀ + ξ)) = μ - (μ₀ + ξ)
theorem w062698.map {μ₀ : w295602 n ℂ} {g : w427199 n ℂ} (t : w062698 D μ₀ ξ μ) (a : w954675 D.L g) : w062698 D (g *ᵥ μ₀) (g *ᵥ ξ) (g *ᵥ μ) := by
  rw [w062698, ← mulVec_add, ← mulVec_sub, ← a.w059037, t]
section
variable (h₀ : v229830 D y₀) (h : v229830 D y) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (t : w062698 D (m₀ D y₀) ξ (m₀ D y))
include h₀ h x0 e t
theorem v999912 (q : u ∈ G D ℂ 1) : ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) ∈ G D ℂ 1 ∧
    ad D.L ℂ (m₀ D y₀) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = -(ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ)) ∧
    ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = ad D.L ℂ (m₀ D y) *ᵥ u := by
  have a := congrArg (· *ᵥ u) (w964515 (w701744 h₀) e).1
  have b := congrArg (· *ᵥ u) (w145241 (w701744 h) t)
  have k := add_mem (w338475 h₀) x0
  simp only [← mulVec_mulVec, w528627 h₀ q, w528627 h (w340815 (sub_mem (w338475 h) k) q), mulVec_neg, zero_mulVec, neg_eq_zero] at a b
  rw [w550753, sub_mulVec, mulVec_sub, v452230 h q, sub_eq_zero] at b
  rw [w605519 u, mulVec_neg, mulVec_neg, ← b, neg_neg, neg_neg]
  exact ⟨neg_mem (w340815 k q), by rw [w512220, add_mulVec, mulVec_add, v452230 h₀ q, v511422 _ ξ, e, a, w846479, neg_mulVec]; abel, rfl⟩
theorem w670964 {χ : w295602 n ℝ} (p₀ : w704041 D y₀ χ) (p : w704041 D y χ) (q : u ∈ G D ℂ 1) (f : ad D.L ℂ (m₀ D y₀) *ᵥ u = -u) :
    ad D.L ℂ (v337716 (((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ u))) *ᵥ (m₀ D y₀ + ξ) = u := by
  have w573381 := w846690 ((-2 : ℝ) • reLm) (w340815 (w338475 h) q)
  have r := w110952 h w573381
  obtain ⟨a, b, c⟩ := v999912 h₀ h x0 e t (v801397 w573381)
  rw [← c] at r
  generalize ad D.L ℂ (v337716 _) *ᵥ (m₀ D y₀ + ξ) = u' at a b r ⊢
  have d := sub_mem a q
  have d' := w340815 (w338475 h) d
  have z : ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = 0 := by
    have e1 := v452230 h d
    have e2 : reLm ∘ (ad D.L ℂ (m₀ D y) *ᵥ (u' - u)) = 0 := funext fun i => by
      simpa [mulVec_sub, sub_eq_zero] using congrFun r i
    generalize ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = x at *
    have w694113 := w110952 h (w846690 imLm d')
    rw [w995578 x, e2, w041534, zero_add] at e1 ⊢
    rw [mulVec_smul, ← smul_neg, smul_right_inj I_ne_zero] at e1
    rw [e1] at w694113
    rw [show imLm ∘ x = 0 from funext fun i => by have := congrFun w694113 i; simp [v337716] at this ⊢; linarith, w041534, smul_zero]
  have z' : ad D.L ℂ (m₀ D y₀) *ᵥ (u' - u) = -(u' - u) := by rw [mulVec_sub, b, f]; abel
  rw [w031915 d] at z z'
  have w020316 : v708981 (ad D.L ℝ y₀ + ad D.L ℝ y) *ᵥ (u' - u) = 0 := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    rw [← w512220, w843244, show v337716 (y₀ + y) = v337716 y₀ + v337716 y from map_add (w228811 n) _ _, w512220, add_mulVec]
    linear_combination (norm := module) z + z')
  refine sub_eq_zero.1 (w325211 fun φ => by_contra fun c => (add_pos (p₀ _ (w846690 φ d) c) (p _ (w846690 φ d) c)).ne' ?_)
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, ← w355267 φ (_ + _), w020316, show φ ∘ (0 : w295602 n ℂ) = 0 from funext fun _ => φ.map_zero]
  simp
theorem w074002 (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (f : ad D.L ℂ (v337716 v) *ᵥ (m₀ D y₀ + ξ) = u) :
    w062698 D (m₀ D y₀) (ξ + u + (s + (2 : ℂ)⁻¹ • ad D.L ℂ (v337716 v) *ᵥ u)) (w539019 D y v s) := by
  obtain ⟨a, -, c⟩ := w934462 (y := y) w573381 hs
  have q := f ▸ (v999912 h₀ h x0 e t (v801397 w573381)).1
  have z : w731930 D ℂ ξ = 0 := by rw [← neg_neg ξ, ← e, ← mulVec_neg, w148651]
  have := t.map a
  rw [w062698, ← c, ← mulVec_add] at this
  rw [w062698, show m₀ D y₀ + (ξ + u + _) = (e2 D s * e2 D (v337716 v)) *ᵥ (m₀ D y₀ + ξ) from ?_, this]
  simp only [w860873 hs, ← mulVec_mulVec]
  simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, f, mulVec_add (ad D.L ℂ s), mulVec_smul, w156768 hs q,
    w612142 hs (w154881 (v801397 w573381) q), w605519 s ξ, w605519 s (m₀ D y₀), v799816 h₀ hs, w454538 (w851052 h) ξ hs, z]
  module
end
end w175273.S
