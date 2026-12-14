import P.M69025
import P.M86360

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

private theorem w449055 (cl : w325526) {g : ℕ} {R : Type} [CommRing R] {C₀ : w569116 R g}
    (ρ : R →+* ℂ) (hρ : Function.Surjective ρ) (w573381 : (C₀.map ρ).v225906) {y : ℂ⸨X⸩} (hy : y ∈ (C₀.map ρ).ring) :
    ∃ y₀ ∈ C₀.ring, v878620 ρ y₀ = y := by
  rw [(cl g ℂ _ w573381).1] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨C₀.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨z₀, hz, rfl⟩ := hz
    exact ⟨y₀ + z₀, add_mem hy hz, map_add _ _ _⟩
  | smul c y _ hy =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨c₀, rfl⟩ := hρ c
    exact ⟨c₀ • y₀, v944768 c₀ hy, w244130 ρ c₀ y₀⟩

private theorem w353929 {g k : ℕ} {R : Type} [CommRing R] (C₀ : w569116 R g) (ρ : R →+* ℂ) (a : Fin k → R) :
    (shift C₀ k a).map ρ = shift (C₀.map ρ) k (fun j => ρ (a j)) := by
  rw [← v435909, shift, map_add, map_sum]
  simp only [w244130]
  rfl

theorem v768555 (cl : w325526) (fa : v861911) {g k : ℕ} {C : ℂ → w569116 ℂ g} {r : ℝ} (hr : (0 : ℂ) ∈ ball 0 r)
    (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (w573381 : ∀ s ∈ ball (0 : ℂ) r, (C s).w658876 = (C 0).w658876 ∧ (C s).v225906) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (C₀ : w569116 (w357069 r) g) (φ₀ f₀ : (w357069 r)⸨X⸩)
      (h₀ : Fin k → (w357069 r)⸨X⸩), C₀.v225906 ∧ φ₀ ∈ C₀.ring ∧ f₀ ∈ C₀.ring ∧ w371391 k φ₀ ∧ w371391 (k + 1) f₀ ∧
      (∀ i, h₀ i ∈ C₀.ring) ∧ (∀ p : ball (0 : ℂ) r, C₀.map (w492717 p) = C p ∧ φ₀.map (w492717 p) = shift (C p) k a ∧
        f₀.map (w492717 p) = (C p).f (k + 1)) ∧ ∀ i, (h₀ i).map (w492717 ⟨0, hr⟩) = (h i).1 := by
  have : Nonempty (ball (0 : ℂ) r) := ⟨⟨0, hr⟩⟩
  obtain ⟨C₀, hC₀, w428092⟩ := fa g _ (w357069 r) (C 0).w658876 (fun p : ball (0 : ℂ) r => C p)
    (fun p => (w573381 p p.2).symm) fun j w => ⟨_, hd j w, fun _ => rfl⟩
  replace w428092 : ∀ p : ball (0 : ℂ) r, C₀.map (w492717 p) = C p := w428092
  obtain ⟨-, -, -, hshift, -⟩ := cl g _ C₀ hC₀
  obtain ⟨hφ, hφ'⟩ := (hshift k hk _).2 ⟨fun j => algebraMap ℂ _ (a j), rfl⟩
  obtain ⟨hf, hf'⟩ := (hshift (k + 1) (by omega) (C₀.f (k + 1))).2 ⟨0, by simp [shift]⟩
  have hlift : ∀ i, ∃ y₀ ∈ C₀.ring, v878620 (w492717 ⟨0, hr⟩) y₀ = (h i).1 := fun i =>
    w449055 cl _ (fun c => ⟨algebraMap ℂ _ c, rfl⟩) (w428092 _ ▸ (w573381 0 hr).2) (w428092 _ ▸ (h i).2)
  choose h₀ hmem hh₀ using hlift
  refine ⟨C₀, _, _, h₀, hC₀, hφ, hf, hφ', hf', hmem, fun p => ⟨w428092 p, ?_, ?_⟩, hh₀⟩
  · rw [w353929, w428092]
    rfl
  · rw [← w428092]
    rfl

end w439130.w705092.w742786
