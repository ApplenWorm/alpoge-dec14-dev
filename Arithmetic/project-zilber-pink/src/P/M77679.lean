import Mathlib
import P.M52385
import P.M19542
import P.M61749
import P.M99660

noncomputable section
namespace w810138.w518232
open Matrix Complex w810138.w881643
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w630612 {𝔩 : Lie g} (h : w522554 𝔩) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔩) : w238469 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have w513829 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    have h0 : (Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A).map (Rat.castHom ℝ) = 0 := by
      rw [h A hA]; simp
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h0
    unfold w238469
    simpa [w513829, toR] using h0
  | zero => simp [w238469]
  | add x y _ _ hx hy =>
    unfold w238469 at *
    rw [transpose_add, add_mul, mul_add]
    calc xᵀ * J (Fin g) ℝ + yᵀ * J (Fin g) ℝ + (J (Fin g) ℝ * x + J (Fin g) ℝ * y)
        = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold w238469 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem w327569 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔩) :
    w040329 τ * Y - Y * w040329 τ ∈ w398963 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have : w040329 τ * (x + y) - (x + y) * w040329 τ = (w040329 τ * x - x * w040329 τ) + (w040329 τ * y - y * w040329 τ) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx

theorem w065168 (c : ℝ) (A : v460876 g ℝ) : toC (c • A) = (c : ℂ) • toC A := by
  ext i j; simp [toC]

theorem w831985 (A : v460876 g ℝ) (M : v460876 g ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, w273380]

theorem w114131 (A : v460876 g ℝ) (M : v460876 g ℂ) :
    (M * toC A).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * toC A := by
  rw [Matrix.map_mul, w273380]

theorem w785647 (c : ℂ) (M : v460876 g ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem w124979 {τ : w300491 g} (h : τ ∈ w499241 g) (s : w300491 g) : w237774 τ s ∈ v034485 τ := by
  have e1 := w854565 h s
  have e2 := w606587 h s
  have w694113 := congrArg (fun M : v460876 g ℂ => M.map (starRingEnd ℂ)) e1
  have w033666 := congrArg (fun M : v460876 g ℂ => M.map (starRingEnd ℂ)) e2
  simp only [w831985, w114131, w785647, map_neg, conj_I, neg_neg] at w694113 w033666
  simp only [v034485, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply w490281
  rw [w081185, w128584, w128584, w482151, mul_add, add_mul, e1, w694113, e2, w033666]
  have : (toC (0 : v460876 g ℝ)) = 0 := by ext i j; simp [toC]
  rw [this]
  module

theorem w310122 {τ : w300491 g} (h : τ ∈ w499241 g) (s : w300491 g) :
    w596062 τ s = toC ((1 / 2 : ℝ) • w237774 τ s) + I • toC ((1 / 2 : ℝ) • (w040329 τ * w237774 τ s)) := by
  have e1 := w854565 h s
  have w694113 := congrArg (fun M : v460876 g ℂ => M.map (starRingEnd ℂ)) e1
  simp only [w831985, w785647, map_neg, conj_I, neg_neg] at w694113
  rw [w065168, w065168, w128584, w482151, mul_add, e1, w694113]
  push_cast
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring


theorem w112135 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔩)
    (hA : Y ∈ v034485 τ) : w040329 τ * Y ∈ w398963 𝔩 := by
  have hz : w040329 τ * Y + Y * w040329 τ = 0 := by
    simpa [v034485, LinearMap.mem_ker] using hA
  have e : w040329 τ * Y = (1 / 2 : ℝ) • (w040329 τ * Y - Y * w040329 τ) := by
    rw [eq_neg_of_add_eq_zero_right hz]; module
  rw [e]; exact Submodule.smul_mem _ _ (w327569 h hY)

theorem w995216 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) (s : w300491 g) :
    w596062 τ s ∈ v015092 𝔩 ↔ w237774 τ s ∈ w398963 𝔩 := by
  rw [w310122 h.1 s, ((w495906 g).2.2 𝔩).1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := Submodule.smul_mem (w398963 𝔩) (2 : ℝ) h1
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  · intro hY
    exact ⟨Submodule.smul_mem _ _ hY,
      Submodule.smul_mem _ _ (w112135 h hY (w124979 h.1 s))⟩

def w431726 (𝔩 : Lie g) (τ : w300491 g) : Submodule ℂ (w300491 g) where
  carrier := {s | s.IsSymm ∧ w596062 τ s ∈ v015092 𝔩}
  add_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.add ht, by rw [w002201]; exact add_mem hs' ht'⟩
  zero_mem' := ⟨isSymm_zero, by simp [w596062]⟩
  smul_mem' := by
    rintro c s ⟨hs, hs'⟩
    exact ⟨hs.smul c, by rw [w354813]; exact Submodule.smul_mem _ c hs'⟩

theorem w703522 (𝔩 : Lie g) (τ : w300491 g) : slice 𝔩 τ = w431726 𝔩 τ :=
  Submodule.span_eq (w431726 𝔩 τ)

theorem w452783 (τ s : w300491 g) (c : ℝ) : w237774 τ ((c : ℂ) • s) = c • w237774 τ s := by
  unfold w237774
  rw [w354813]
  ext i j
  simp
  ring

theorem w793571 (τ s t : w300491 g) : w237774 τ (s + t) = w237774 τ s + w237774 τ t := by
  ext i j
  simp [w237774, w002201]
  ring

theorem w176235 {τ : w300491 g} (h : τ ∈ w499241 g) {s t : w300491 g} (hst : w237774 τ s = w237774 τ t) :
    s = t := by
  have e := w599500 τ s
  rw [hst, w599500 τ t] at e
  have hy : IsUnit ((τ.map im).map ofReal) := by
    exact h.2.isUnit.map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin g) (Fin g) ℝ →+* Matrix (Fin g) (Fin g) ℂ)
  have e2 := smul_right_injective (w300491 g) (by norm_num : (4 : ℂ) ≠ 0) e
  exact (hy.mul_left_cancel (hy.mul_right_cancel e2)).symm

theorem w362359 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ)
    (hex : ∀ Y ∈ v034485 τ, w238469 Y → ∃ s : w300491 g, s.IsSymm ∧ w237774 τ s = Y) :
    Module.finrank ℝ ↥(w398963 𝔩 ⊓ v034485 τ) = 2 * Module.finrank ℂ ↥(w431726 𝔩 τ) := by
  rw [← finrank_real_of_complex]
  let f : ↥(w431726 𝔩 τ) →ₗ[ℝ] ↥(w398963 𝔩 ⊓ v034485 τ) :=
    { toFun := fun s => ⟨w237774 τ s.1, (w995216 h s.1).1 s.2.2, w124979 h.1 s.1⟩
      map_add' := fun s t => Subtype.ext (w793571 τ s.1 t.1)
      map_smul' := fun c s => Subtype.ext (w452783 τ s.1 c) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => Subtype.ext (w176235 h.1 (congrArg Subtype.val hst)), ?_⟩
    rintro ⟨Y, w722820, w594193⟩
    obtain ⟨s, hs, rfl⟩ := hex Y w594193 (w630612 h.2.1 w722820)
    exact ⟨⟨s, hs, (w995216 h s).2 w722820⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

theorem w917354 {τ₀ : w300491 g} (𝔩 : Lie g) (h : w496948 𝔩 τ₀)
    (hex : ∀ Y ∈ v034485 τ₀, w238469 Y → ∃ s : w300491 g, s.IsSymm ∧ w237774 τ₀ s = Y) :
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ w237774 τ₀ s ∈ w398963 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ w596062 τ₀ s ∈ v015092 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = w457948 𝔩 τ₀ ∧
      Module.finrank ℝ ↥(w398963 𝔩 ⊓ v034485 τ₀) = 2 * w457948 𝔩 τ₀ := by
  have hr := w362359 h hex
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [w703522]; exact and_congr_right fun _ => w995216 h s
  · rw [w703522]; exact Iff.rfl
  · rw [w703522]; unfold w457948; omega
  · unfold w457948; omega

end w810138.w518232
