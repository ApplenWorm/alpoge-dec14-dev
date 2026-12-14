module

public import P.M68084
public import P.M77331
public import P.M36691

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w904143

section w892115
variable {L : Type*} [w694147 L]

theorem w636537 {f g k : L → ℝ} (w085608 : f ⊥ = 0) (w586492 : g ⊥ = 0) (w450000 : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : w560912 L} (hx : (Set.range x.step).Finite) :
    w560912.w615686 f x - w560912.w615686 g x ≤ w560912.w615686 k x := by
  have hf := w925553.w591381 w085608 hx
  have hg := w925553.w591381 w586492 hx
  have hk := w925553.w591381 w450000 hx
  rw [w925553.w581256 hf, w925553.w581256 hg, w925553.w581256 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end w892115

variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w746866
variable {j : ℕ} {s : OnePoint K} {c : v174840 M} {F : w775528 Λ M →o M.Sub Unit} (hF : w746866 j s c F)
include hF

private theorem w528490 (y : M.F) (i : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) :
    w775528.v748064 s y (w775528.gen Λ (j + i) 𝔟 h) - w775528.v748064 s ((Λ.Q j)⁻¹ • c.z) (w775528.gen Λ (j + i) 𝔟 h) ≤
      w530770 (w560912.v777704 (F (w775528.gen Λ (j + i) 𝔟 h))) (c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.w955518 j).ne'
    rw [← mul_smul]
    congr 1
    simp only [w143928.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have w954380 : ∀ w, (c.smul (Λ.q ^ i)).w954380.w392085 w = c.w954380.w392085 w := fun w =>
    w560912.ext (funext fun a => hF.w599720 i _)
  have count := 𝔟.w845308 (w783438 (Λ.v485831 (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [w954380, w972463, w221066, scale, scale, w322504.w976979.w392085, w560912.w903514, ← w658576, w659468] at count
  rw [w775528.w176096, w775528.w176096, hF.gen, w657597.w407179, w657597.w407179, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.w955518 _))]
  exact count

theorem w083935 (y : M.F) (x : w775528 Λ M) : w775528.v748064 s y x - w775528.v748064 s ((Λ.Q j)⁻¹ • c.z) x ≤
    w530770 (w560912.v777704 (F x)) (c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (w919496.w454414 (w181668 j)
    (f := fun x => w775528.v748064 s y x - w775528.v748064 s z x - w530770 (w560912.v777704 (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < w225675 y + w225675 z + w225675 w + 1 := by linarith [w603083 y, w603083 z, w603083 w]
    refine ⟨(ε / (w225675 y + w225675 z + w225675 w + 1)) ^ 2, by positivity, fun x' w305471 => ?_⟩
    have root : √(w919496.v560712 x x') ≤ ε / (w225675 y + w225675 z + w225675 w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, w305471.le⟩
    have h₁ := w775528.w253446 s y x x'
    have h₂ := w775528.w253446 s z x' x
    have h₃ := (abs_le.1 (w560912.w335166 (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.w836243 x x')) (w603083 w)
    rw [w919496.w640794] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (w919496.v560712 x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.w528490 y i 𝔟 h)

theorem w253446 (y : M.F) (ξ : w628217 Λ M) : w628217.v748064 s y ξ - w628217.v748064 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    w530770 (c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (w560912.v470658 F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (w628217.v748064 s u : w628217 Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨w225675 u, w603083 u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (w628217.w168996 ξ η s u)).continuous
  refine w560912.w905942.induction (P := fun ξ => w628217.v748064 s y ξ - w628217.v748064 s z ξ ≤
    w530770 w (w560912.v470658 F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (w491093.comp (continuous_const.prodMk (w560912.w670827 F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, w775528.v748064 s u (⊤ : w775528 Λ M) = u.v463997 := fun u => by rw [← w775528.w070763, w775528.w075439, w560912.w259590]
  have bot : ∀ u : M.F, w775528.v748064 s u (⊥ : w775528 Λ M) = 0 := fun u => by
    rw [← w775528.w985357, w775528.w075439, w560912.w390320, w468558]
  have w453110 : y.v463997 = z.v463997 + w.v463997 := by
    have law : (c.w954380.w392085 y).v463997 = y.v463997 := by rw [w560912.v463997, w322504.w976979.w531824, w560912.v463997]
    rw [hw, w560912.w115079, (c.w224517.smul _).v463997, law]
    ring
  have le := w636537 (k := fun x => w530770 (w560912.v777704 (F x)) w) (bot y) (bot z)
    (by rw [hF.v906890, w560912.w390320, w468558]) (by rw [top, top, hF.top, w560912.w259590, w453110, add_sub_cancel_left])
    (hF.w083935 y) hξ
  rw [w044525, w560912.w911232]
  simpa only [w628217.v748064, w560912.w615686, w560912.w040377, hF.top] using le
end w746866

end w904492.w904143
end w357961
