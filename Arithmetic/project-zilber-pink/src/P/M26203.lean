module

public import P.M65867
public import P.M94857

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w903466
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {n n' x y z : X} {𝒦 : Set X}

theorem w478944.w379518 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [w478944.w593003 (w586972 h a) (w586972 h b) (hx.v391426 a) (hy.v391426 a)
    (hx.v391426 b) (hy.v391426 b) (((w216329 h).smul a).v391426 b), w224828]

theorem w478944.w740600 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hz : w478944 n n' z) (a : ℝ≥0) :
    w530770 z (x ⊞₂ a • n) = w530770 z x + a * w530770 z n := by
  rw [w478944.w828581 (w586972 h a) (hx.v391426 a) (hz.v391426 a), w659468]

theorem w062227.shift (flat : w062227 𝒦) (h : n ⊞₂ n' = 0) (w403448 : ∀ x ∈ 𝒦, w478944 n n' x) :
    w062227 {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} := by
  have w153357 := w216329 h
  have key : ∀ t s, w478944 n n' t → w478944 n n' s → ∀ a : ℝ≥0, w530770 t (s ⊞₂ a • n) = w530770 t s + a * w530770 t n :=
    fun t s ht hs a => w478944.w740600 h hs ht a
  refine ⟨⟨0, flat.zero, 0, by simp⟩, ?_, ?_, ?_⟩
  · rintro c _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [w658576, mul_smul]⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, w478944.w379518 h (w403448 x hx) (w403448 y hy) a b⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have w322294 := w403448 x hx
    have w978985 := w403448 y hy
    have w044465 := w403448 z hz
    have w122272 := w478944.box h w322294 w978985
    have w857491 : w478944 n n' (z ⊞₂ c • n) := w478944.box h w044465 (w153357.smul c)
    have e1 : w530770 (z ⊞₂ c • n) (x ⊞₂ y) = w530770 z x + w530770 z y + c * (w530770 n x + w530770 n y) := by
      rw [w044525, key _ _ w122272 w044465, w044525 (x ⊞₂ y) z, flat.add x hx y hy z hz,
        w044525 (x ⊞₂ y) n, w478944.w772878 h w322294 w978985]
    have e2 : ∀ t, w478944 n n' t → w530770 (z ⊞₂ c • n) t = w530770 z t + c * w530770 n t := by
      intro t pt
      rw [w044525, key _ _ pt w044465, w044525 t z, w044525 t n]
    rw [w478944.w379518 h w322294 w978985, key _ _ w857491 w122272, key _ _ w857491 w322294, key _ _ w857491 w978985, e1, e2 x w322294, e2 y w978985,
      e2 n w153357]
    push_cast
    ring

end w357961.w903466
