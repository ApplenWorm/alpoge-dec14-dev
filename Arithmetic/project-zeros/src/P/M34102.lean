module

public import P.M45441
public import P.M00188

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

namespace w904492.w327685
variable {K : Type} [Field K] {M : w322504.{0} K} {z : M.F} {r r' : ℕ}

theorem w694196 (h : w327685 z r) : z.v804745 r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem w990939 (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.v804745 r) : w327685 z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (by linarith)⟩
theorem v558824 (h : w327685 z r) (le : r ≤ r') : w327685 z r' :=
  h.mono le
theorem w266065 (h : w327685 z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  have hW := h.w694196
  simpa using w095602 (f := fun a => χ (z.step a)) one_pos (r := r)
    (fun a => by simp [← h.1 a]) (fun a ha => by simp [hW.low a (by simpa using ha), h₁])
    fun a ha => by simp [hW.high a (by simpa using ha), h₀]
theorem w789712 {y : M.F} (hy : w327685 y r) (hz : w327685 z r') : w327685 (y ⊞₂ z) (r + r') :=
  hy.box hz
end w904492.w327685

namespace v746865.w493815
variable {A : v746865} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem v558824 (h : A.w493815 lam c y) (le : c ≤ c') : A.w493815 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.v558824 (by gcongr)⟩
theorem box (hy : A.w493815 lam c y) (hz : A.w493815 lam c' z) :
    A.w493815 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, by rw [add_mul]; exact (hy J).2.w789712 (hz J).2⟩
private theorem w028290 {w : A.M.F} {r : ℕ} (h : w904492.w327685 w r) (g : w354531 v642603) :
    w904492.w327685 (A.tow058570.v481252 g w) r := by
  have e b := congrArg (w560912.step · b) (A.tow058570.w396783 g)
  refine ⟨fun a => by simp only [w058570.w372066, ← h.1 a], ?_, ?_⟩
  · simpa [w058570.w372066, w560912.w767154, h.2.1] using e 0
  · simpa [w058570.w372066, w560912.w767154, h.2.2] using e 1
theorem v481252 (hy : A.w493815 lam c y) (g : ℕ → w354531 v642603) :
    A.w493815 lam c fun J => A.tow058570.v481252 (g J) (y J) :=
  fun J => ⟨(hy J).1.v481252 _, w028290 (hy J).2 _⟩
theorem const (A : v746865) (lam : ℕ → ℕ) : A.w493815 lam 1 fun J => w560912.const (lam J) := fun J =>
  ⟨by simpa [w560912.w787464] using w152852.v665726.v933416 (A := A) (lam J : ℝ),
    by simpa [w560912.w787464] using w904492.w327685.v665726.v933416 (lam J : ℤ)⟩
theorem w694196 (h : A.w493815 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).v804745 c := by
  refine ((h J).2.w694196.smul _).mono ?_
  rcases eq_or_ne (lam J : ℝ) 0 with h0 | h0 <;> simp [h0, mul_comm (c : ℝ)]
end v746865.w493815

theorem w560912.w177046 {L : Type*} [w694147 L] {n : ℕ} (hn : n ≠ 0) (y : w560912 L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  simp [w560912.w927538, hn]
end w357961
