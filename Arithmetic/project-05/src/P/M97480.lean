module

public import P.M62941

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField w351061 w439130.V.w618655 w533159

private theorem w194681 {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (α β γ δ z w : K) :
    φ (w689432 α β γ δ z w) = w689432 (φ α) (φ β) (φ γ) (φ δ) (φ z) (φ w) := by
  simp [w689432]

private theorem w643438 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 ^ (2 * G (G g) + 1) ≤ G' g := by
  have hG := h.1
  have hb : G (G g) ≤ G^[2] g := le_rfl
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.w397981 g) (by norm_num))
  have h3 : 3 ≤ G^[4] g := le_trans (by norm_num) (hG.up (hG.w397981 g) (by norm_num))
  exact h.le (hG.v049081 h3 (hG.v707039 (hG.v904578 h2 hb) h1)) (by norm_num)

theorem w349686 : w677483 := by
  intro G G' hL hD hC hQ hF g S p hS hp hp0 hp1 hp2
  obtain ⟨hinj, hpS, hpd⟩ := hp
  have w579870 : ∀ i, w024773 g (p i) 0 := fun i => by rw [← hp0]; exact hpd i 0
  have w110546 : ∀ i, w024773 g (p i) 1 := fun i => by rw [← hp1]; exact hpd i 1
  have w753407 : (0 : ℂ) ∈ S := by rw [← hp0]; exact hpS 0
  have w828293 : (1 : ℂ) ∈ S := by rw [← hp1]; exact hpS 1
  obtain ⟨F, _, _, τ, φ, w172889, w968312, w202621, w774704⟩ :=
    hQ g S (p 2) hS w753407 w828293 (hpS 2) hp2 (w579870 2) (w110546 2)
  choose q hq using fun i => Set.mem_range.mp (w202621 (hpS i))
  have hT : w239507 τ (φ ⁻¹' S) := by
    intro x hx y hy
    obtain ⟨t, hdist⟩ := hS _ hx _ hy
    refine ⟨t, φ.injective ?_⟩
    rw [map_mul, w968312, map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hdist]
    simp
  have w679150 : ∀ i, q i ∈ φ ⁻¹' S := fun i => by
    rw [Set.mem_preimage, hq]
    exact hpS i
  have w470675 : Function.Injective q := fun i j h => hinj (by rw [← hq, ← hq, h])
  have w348626 : ∀ i, ht (q i) ≤ G g := fun i =>
    w774704 _ (by rw [hq]; exact w579870 i) (by rw [hq]; exact w110546 i)
  have w752278 : ∀ x ∈ φ ⁻¹' S, ht x ≤ G (G g) → ∀ i, w024773 (G' g) (φ x) (p i) := by
    intro x hx hxh i
    have hb : (G g : ℝ) ≤ G (G g) := by exact_mod_cast (hL.1.v269580 _).le
    obtain ⟨t, hdist⟩ := hS _ hx _ (hpS i)
    rw [← hq i]
    refine (hD F τ φ w968312 _ x (q i) hxh ((w348626 i).trans hb) ⟨t, ?_⟩).mono (w643438 hL g)
    rw [Complex.dist_eq, hq, hdist]
  rcases hF (G g) F τ (φ ⁻¹' S) q w172889 hT w470675 w679150 w348626 with
    w264725 | ⟨α, β, γ, δ, w713276, ⟨e, he⟩, hoff⟩
  · left
    intro z hz i
    obtain ⟨x, rfl⟩ := w202621 hz
    exact w752278 x hz (w264725 x hz) i
  right
  have w050337 : ∀ x, w689432 α β γ δ x (τ x) = 0 →
      w689432 (φ α) (φ β) (φ γ) (φ δ) (φ x) (starRingEnd ℂ (φ x)) = 0 := fun x h => by
    rw [← w968312, ← w194681, h, map_zero]
  have hne' : φ α ≠ 0 ∨ φ β ≠ 0 ∨ φ γ ≠ 0 ∨ φ δ ≠ 0 := by
    simpa only [map_ne_zero] using w713276
  have w254759 : φ (q (e 0)) ≠ φ (q (e 1)) := fun h => by
    simpa using e.injective (w470675 (φ.injective h))
  obtain ⟨Γ, hΓ, hon⟩ := hC _ _ _ _ _ _ hne' w254759 (w050337 _ (he 0)) (w050337 _ (he 1))
  refine ⟨Γ, hΓ, ⟨e, fun k => ?_⟩, ?_⟩
  · rw [← hq]
    exact hon _ (w050337 _ (he k))
  · rintro z ⟨hz, w242274⟩ i
    obtain ⟨x, rfl⟩ := w202621 hz
    exact w752278 x hz (hoff x hz fun h => w242274 (hon _ (w050337 x h))) i

end w387988.w206840
