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
  rw [w478944.w593003 (w586972 h a) (w586972 h b) (hx.v391426 a) (hy.v391426 a) (hx.v391426 b)
    (hy.v391426 b) (((w216329 h).smul a).v391426 b), w224828]

theorem w478944.w740600 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hz : w478944 n n' z) (a : ℝ≥0) :
    w530770 z (x ⊞₂ a • n) = w530770 z x + a * w530770 z n := by
  rw [w478944.w828581 (w586972 h a) (hx.v391426 a) (hz.v391426 a), w659468]

theorem w062227.shift (flat : w062227 𝒦) (h : n ⊞₂ n' = 0) (w403448 : ∀ x ∈ 𝒦, w478944 n n' x) :
    w062227 {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [w658576, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, w478944.w379518 h (w403448 x hx) (w403448 y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have w776711 : w478944 n n' (z ⊞₂ c • n) := w478944.box h (w403448 z hz) ((w216329 h).smul c)
    have inner : ∀ u ∈ 𝒦, w530770 (z ⊞₂ c • n) u = w530770 z u + c * w530770 n u := fun u hu => by
      rw [w044525, w478944.w740600 h (w403448 z hz) (w403448 u hu), w044525 u, w044525 u]
    rw [w478944.w379518 h (w403448 x hx) (w403448 y hy), w478944.w740600 h (w403448 _ hxy) w776711, w478944.w740600 h (w403448 x hx) w776711,
      w478944.w740600 h (w403448 y hy) w776711, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      w478944.w772878 h (w403448 x hx) (w403448 y hy), NNReal.coe_add]
    ring

end w357961.w903466
