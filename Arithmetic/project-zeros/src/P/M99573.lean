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
  rw [w925553.w581256 hf, w925553.w581256 hg,
    w925553.w581256 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  have := le (x.step a)
  dsimp only
  split_ifs <;> linarith
end w892115

variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w746866
variable {j : ℕ} {s : OnePoint K} {c : v174840 M} {F : w775528 Λ M →o M.Sub Unit} (hF : w746866 j s c F)
include hF

private theorem w528490 (y : M.F) (i : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) :
    w775528.v748064 s y (w775528.gen Λ (j + i) 𝔟 h) - w775528.v748064 s ((Λ.Q j)⁻¹ • c.z) (w775528.gen Λ (j + i) 𝔟 h) ≤
      w530770 (w560912.v777704 (F (w775528.gen Λ (j + i) 𝔟 h))) (c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [w143928.Q, pow_add]; push_cast; ring
  have w890153 : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u => by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.w955518 j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).w954380.w392085 u = c.w954380.w392085 u := fun u =>
    w560912.ext (funext fun a => hF.w599720 i (u.step a))
  have key := w657597.w845308 (w783438 (Λ.v485831 (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [w972463, ← w890153, w221066, ← w890153, hd, w322504.w976979.w547964, ← w658576, w659468] at key
  rw [w775528.w176096, w775528.w176096, w657597.w407179, w657597.w407179, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.w955518 (j + i)), w210189, mul_comm]
  exact key

theorem w083935 (y : M.F) (x : w775528 Λ M) : w775528.v748064 s y x - w775528.v748064 s ((Λ.Q j)⁻¹ • c.z) x ≤
    w530770 (w560912.v777704 (F x)) (c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  set C := w225675 y + w225675 z + w225675 w
  have hC : 0 ≤ C := by have := w603083 y; have := w603083 z; have := w603083 w; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := w181668 j x ((ε / (C + 1)) ^ 2) (by positivity)
  set t := √(w919496.v560712 x (w775528.gen Λ (j + i) 𝔟 h))
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h1 := w775528.w253446 s y x (w775528.gen Λ (j + i) 𝔟 h)
  have h2 := w775528.w253446 s z (w775528.gen Λ (j + i) 𝔟 h) x
  have h3 := w528490 hF y i 𝔟 h
  rw [← hz, ← hw] at h3
  have h4 := (abs_le.1 (w560912.w335166 (F (w775528.gen Λ (j + i) 𝔟 h)) (F x) w)).2
  have h5 : √(w919496.v560712 (F (w775528.gen Λ (j + i) 𝔟 h)) (F x)) ≤ t := by
    exact (Real.sqrt_le_sqrt (hF.w836243 _ _)).trans_eq (by rw [w919496.w640794])
  rw [w919496.w640794] at h2
  have w911673 := mul_le_mul_of_nonneg_left h5 (w603083 w)
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

theorem w253446 (y : M.F) (ξ : w628217 Λ M) : w628217.v748064 s y ξ - w628217.v748064 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    w530770 (c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (w560912.v470658 F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have w937902 : ∀ u : M.F, w775528.v748064 s u (⊥ : w775528 Λ M) = 0 := fun u => by
    rw [← w775528.w985357 (Λ := Λ), w775528.w075439, w560912.w390320, w468558]
  have ctop : ∀ u : M.F, w775528.v748064 s u (⊤ : w775528 Λ M) = u.v463997 := fun u => by
    rw [← w775528.w070763 (Λ := Λ), w775528.w075439, w560912.w259590]
  have cont : ∀ u : M.F, Continuous fun η : w628217 Λ M => w628217.v748064 s u η := fun u =>
    (LipschitzWith.of_le_add_mul' (w225675 u) fun η η' => by
      linarith [w628217.w168996 η η' s u]).continuous
  have w005232 : IsClosed {η : w628217 Λ M | w628217.v748064 s y η - w628217.v748064 s z η ≤ w530770 w (w560912.v470658 F hF.val hF.top η)} :=
    isClosed_le ((cont y).sub (cont z))
      (w491093.comp (continuous_const.prodMk (w560912.w670827 F hF.val hF.top).continuous))
  refine w005232.closure_subset_iff.2 (fun η hη => ?_) (w560912.w905942 ξ)
  have e : w530770 w (w560912.v470658 F hF.val hF.top η) = w560912.w615686 (fun x => w530770 (w560912.v777704 (F x)) w) η := by
    rw [w044525, w560912.w911232]; simp only [w560912.w615686, w560912.w040377, hF.top]
  simp only [Set.mem_ofPred_eq, w628217.v748064, e]
  refine w636537 (w937902 y) (w937902 z) (by rw [hF.v906890, w560912.w390320, w468558]) ?_ (hF.w083935 y) hη
  rw [ctop, ctop, hF.top, w560912.w259590, w560912.w115079, w322504.w976979.w011751, w560912.w064075, w560912.w064075,
    c.w224517.v463997]
  ring
end w746866

end w904492.w904143
end w357961
