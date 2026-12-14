module

public import P.M82466
import P.M24748

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w775528
theorem w511013 (s : OnePoint K) (z : M.F) : ∃ c : w775528 Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.w407179 Λ f s z) ∧
      ∀ x y, c x - c y ≤ w225675 z * √(w919496.v560712 x y) :=
  w362699.w274474 s z
def v748064 (s : OnePoint K) (z : M.F) : w775528 Λ M → ℝ := (w511013 s z).choose
theorem w176096 (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) :
    v748064 s z (gen Λ f 𝔟 h) = 𝔟.w407179 Λ f s z :=
  (w511013 s z).choose_spec.1 ..
theorem w253446 (s : OnePoint K) (z : M.F) (x y : w775528 Λ M) :
    v748064 s z x - v748064 s z y ≤ w225675 z * √(w919496.v560712 x y) :=
  (w511013 s z).choose_spec.2 ..
private theorem w950000 (s) (z : M.F) : w362699.w266745 s z (v748064 (Λ := Λ) s z) :=
  (w511013 s z).choose_spec
theorem w107534 (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) :
    v201174 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.v201174 / Λ.Q f) :=
  w362699.w107534 ..
theorem w537502 (S : M.Sub Unit) : v201174 (w220534 Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [w362699.w082076]
  exact (w362699.w107534 ..).trans (by simp [(w657597.w079396 S).2])
theorem w930467 (x : ℕ → w775528 Λ M) (y : w775528 Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i => w919496.v560712 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, v201174 (x i) ≤ c) : v201174 y ≤ c :=
  w362699.w930467 _ _ _ h hc
theorem w409602 (x : w775528 Λ M) (h : v201174 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, w623087 Λ x.1 f 𝔟 ε ∧ 𝔟.v201174 / Λ.Q f ≤ (v201174 x).toReal + ε := by
  obtain ⟨g, ⟨𝔠, hc, hd, hq⟩, hg⟩ :=
    ((w362699.w409602 x h hε).and (eventually_ge_atTop f₀)).exists
  exact ⟨g, hg, 𝔠, (w362699.w752718 hc).2 hd, hq⟩
theorem w315555 (x y : w775528 Λ M) : v201174 (x ⊔ y) + v201174 (x ⊓ y) ≤ v201174 x + v201174 y :=
  w362699.w315555 ..
theorem drop (x y : w775528 (w143928.v122109 K) M) (T : Finset (OnePoint K)) :
    v201174 (x ⊔ y) + v201174 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤
      v201174 x + v201174 y :=
  w362699.drop ..
theorem w075439 (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    v748064 s z (w220534 Λ S) = w530770 (w560912.v777704 S) z :=
  (w950000 s z).w220534 S
theorem w179061 (s : OnePoint K) (x : w775528 Λ M) : v748064 s (0 : M.F) x = 0 :=
  (w950000 s 0).v665726 x
theorem w142629 (s : OnePoint K) (z : M.F) (a : ℝ) (x : w775528 Λ M) :
    v748064 s (z.v933416 a) x = v748064 s z x + a * val x :=
  (w950000 s z).v933416 (w950000 s (z.v933416 a)) x
theorem w499933 (s : OnePoint K) {x y : w775528 Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    v748064 s z x - v748064 s z y ≤ v748064 s z' x - v748064 s z' y :=
  (w950000 s z).w898301 (w950000 s z') h hz
theorem w460896 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : w775528 (w143928.v122109 K) M) : v748064 s z x = w530770 (w560912.v777704 (x.1 s)) z :=
  (w950000 s z).v225305 h₀ h₁ x
end w775528
end w904492
end w357961
