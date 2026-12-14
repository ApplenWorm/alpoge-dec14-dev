import P.M26430
import P.M44677

namespace w439130.w902588

open Module
open scoped NNReal

namespace w368819

theorem w007182 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν : V → ℝ≥0) {r : ℕ}
    (e : Fin r → V) (hr : r = 0) : w907786 Ω ν e = 1 := by
  subst hr
  simp [w907786]

theorem w892585 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) :
    drop ν ν' (⊥ : Submodule Ω V) = 0 := by
  unfold drop
  rw [w007182 ν _ (finrank_bot Ω V), w007182 ν' _ (finrank_bot Ω V), sub_self]

theorem w328339 (hN : w041818) {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [AddCommGroup V'] [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
    (f : V →ₗ[Ω] V') (W : Submodule Ω V) (φ : ℝ≥0) (hW : v885827 b ν W) (hW' : v885827 b ν' (W.map f))
    (hφ : 0 < φ) (hle : ∀ v ∈ W, ν' (f v) ≤ φ * ν v) :
    w553964 (w907786 Ω (v687809 ν f W) (v929462 (W.map f))) + finrank Ω (W.map f) * w553964 φ ≤
      w553964 (w907786 Ω ν' (v929462 (W.map f))) := by
  obtain ⟨hq, hex⟩ := (hN Ω V V' b).w799526 ν f W hW
  have key : ∀ y ∈ W.map f, φ⁻¹ * ν' y ≤ v687809 ν f W y := by
    intro y hy
    obtain ⟨v, w573381, rfl, w008990⟩ := hex y hy
    rw [← w008990, inv_mul_le_iff₀ hφ]
    exact hle v w573381
  have h := (hN Ω V' V' b).w028512 (v687809 ν f W) ν' (W.map f) ⊥ φ⁻¹ hq hW' bot_le (inv_pos.mpr hφ) key
  rw [w892585, finrank_bot, w012748] at h
  simp only [drop] at h
  push_cast at h
  linarith

end w368819

open w368819 in
theorem w979835 : w021892 := by
  intro hN hM _ hB hQ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' f W φ hν hν' hφ w398641 hle
  have hML := hM L Ω t hb
  obtain ⟨hμ, w549592⟩ := hQ L Ω t hb V V' V'' ν f W hν
  have hfin : FiniteDimensional Ω (W.map f) := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, w217862⟩ := w621096 (W.map f)
  have w611074 : w092911 (fun b => v687809 (ν b) f W) (Submodule.span Ω (Set.range (v929462 (W.map f)))) := by
    rw [w217862]; exact hμ
  have w032713 : w092911 ν' (Submodule.span Ω (Set.range (v929462 (W.map f)))) := by
    rw [w217862]; exact hν'
  have h1 := (hB L Ω t hb V' V' V'' (fun b => v687809 (ν b) f W) _ _ w611074 hi).1
  have h2 := (hB L Ω t hb V' V' V'' ν' _ _ w032713 hi).1
  have w683593 : v114827 fun b : w267866 L t => (finrank Ω (W.map f) : ℝ) * w553964 (φ b) :=
    v114827.map₂ hML.both (fun x _ => (finrank Ω (W.map f) : ℝ) * x) (by simp) w398641 w398641
  have hsum : v114827 fun b : w267866 L t =>
      w553964 (w907786 Ω (v687809 (ν b) f W) (v929462 (W.map f))) + (finrank Ω (W.map f) : ℝ) * w553964 (φ b) :=
    v114827.map₂ hML.both (fun x y => x + y) (by simp) h1 w683593
  have hmono := hML.w327158.mono hML.both hsum h2 fun b =>
    w328339 hN b.1 (ν b) (ν' b) f W (φ b) (hν.1 b) (hν'.1 b) (hφ b) (hle b)
  have w081924 := hML.w327158.add _ _ h1 w683593
  have w387345 := hML.w327158.smul (finrank Ω (W.map f) : ℝ) _ w398641
  rw [← w549592]
  unfold w180682
  have e1 : (v463997 fun b : w267866 L t =>
      w553964 (w907786 Ω (v687809 (ν b) f W) (v929462 (W.map f))) + (finrank Ω (W.map f) : ℝ) * w553964 (φ b)) =
      v463997 (fun b : w267866 L t => w553964 (w907786 Ω (v687809 (ν b) f W) (v929462 (W.map f)))) +
        (finrank Ω (W.map f) : ℝ) * v463997 (fun b : w267866 L t => w553964 (φ b)) := by
    rw [← w387345]
    exact w081924
  linarith

end w439130.w902588
