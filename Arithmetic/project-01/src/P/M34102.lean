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
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem w990939 (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.v804745 r) : w327685 z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem v558824 (h : w327685 z r) (le : r ≤ r') : w327685 z r' := w990939 h.1 (h.w694196.mono (Nat.cast_le.2 le))

theorem w266065 (h : w327685 z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (w438137.2 h).w266065 one_pos χ h₀ h₁ (r := r) (by simp)

theorem w789712 {y : M.F} (hy : w327685 y r) (hz : w327685 z r') : w327685 (y ⊞₂ z) (r + r') :=
  w438137.1 (Nat.cast_add (R := ℝ) r r' ▸ (w438137.2 hy).box one_pos (w438137.2 hz))
end w904492.w327685

namespace v746865.w493815
variable {A : v746865} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem v558824 (h : A.w493815 lam c y) (le : c ≤ c') : A.w493815 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.v558824 (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.w493815 lam c y) (hz : A.w493815 lam c' z) : A.w493815 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.w789712 (hz J).2⟩

theorem v481252 (hy : A.w493815 lam c y) (g : ℕ → w354531 v642603) : A.w493815 lam c fun J => A.tow058570.v481252 (g J) (y J) :=
  fun J => ⟨(hy J).1.v481252 _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (v747052.Hom.w922136 _), (congrArg _ (hy J).2.2.2).trans (v747052.Hom.w696044 _)⟩

theorem const (A : v746865) (lam : ℕ → ℕ) : A.w493815 lam 1 fun J => w560912.const (lam J) := fun J => by
  refine ⟨by simpa only [w560912.w787464] using w152852.v665726.v933416 (lam J), .w990939 (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [w560912.w683294, this]
  · exact fun a ha => w560912.w747297 (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => w560912.w185575 (by simpa using ha)

theorem w694196 (h : A.w493815 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).v804745 c := by
  refine ((h J).2.w694196.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end v746865.w493815

theorem w560912.w177046 {L : Type*} [w694147 L] {n : ℕ} (hn : n ≠ 0) (y : w560912 L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [w560912.w927538 (by simpa using hn)]
  simp

end w357961
