import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w280810

variable {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]

theorem w380268 (hD : v329938) (p m : ℕ) (τ : Fin p → K)
    (hτ : AlgebraicIndependent L τ) :
    ∃ ev : w187923 L K p m →ₗ[K] K, ∀ f, ev (v440608 L m τ f) = f := by
  obtain ⟨D, hD1⟩ := (hD L K p).1 τ hτ
  obtain ⟨ev, w000881⟩ := (hD L K p).2.2 m D
  refine ⟨ev, fun f => ?_⟩
  have h1 : v015178 D τ = 1 := by
    have : (Matrix.of fun a i => D a (τ i)) = 1 := by
      ext a i
      simp [hD1, Matrix.one_apply]
    simp [v015178, this]
  simp [v440608, map_smul, w000881, h1]

theorem w533430 (hD : v329938) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f g : K} : v440608 L m τ f = v440608 L m τ g ↔ f = g := by
  obtain ⟨ev, w000881⟩ := w380268 hD p m τ hτ
  exact ⟨fun h => by simpa [w000881] using congrArg ev h, fun h => h ▸ rfl⟩

theorem w956362 (hD : v329938) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f : K} : v440608 L m τ f ≠ 0 ↔ f ≠ 0 := by
  have h0 : (0 : w187923 L K p m) = v440608 L m τ 0 := by simp [v440608]
  rw [h0, Ne, Ne, w533430 hD hτ]

omit [CharZero L] in
theorem w579314 {p m : ℕ} (τ : Fin p → K) (g f : K) :
    g • v440608 L m τ f = v440608 L m τ (g * f) := by
  simp [v440608, smul_smul]

end w280810

open w280810 in
theorem w280810 : w515936 := by
  intro hD L K _ _ _ _ E p m τ f hτ
  have w855932 : AlgebraicIndependent L fun a => (τ a : K) :=
    hτ.map' (f := E.val) Subtype.val_injective
  constructor
  · rintro ⟨h0, g, hg, hgi⟩
    have w029106 : f 0 ≠ 0 := (w956362 hD hτ).1 h0
    have hrel : ∀ i, f i.succ = g i * f 0 := fun i => by
      rw [← w533430 hD hτ (m := m), ← w579314]; exact hgi i
    refine ⟨(w956362 hD w855932).2 (by simpa using w029106), fun i => (g i : K),
      hg.map' (f := E.val) Subtype.val_injective, fun i => ?_⟩
    rw [w579314, w533430 hD w855932, hrel i]
    simp
  · rintro ⟨h0, g, hg, hgi⟩
    have w029106 : (f 0 : K) ≠ 0 := (w956362 hD w855932).1 h0
    have w260546 : f 0 ≠ 0 := fun h => w029106 (by simp [h])
    have hrel : ∀ i, (f i.succ : K) = g i * f 0 := fun i => by
      rw [← w533430 hD w855932 (m := m), ← w579314]; exact hgi i
    have hg' : (fun i => ((f i.succ / f 0 : E) : K)) = g := by
      funext i
      simp [hrel i, w029106]
    refine ⟨(w956362 hD hτ).2 w260546, fun i => f i.succ / f 0, ?_, fun i => ?_⟩
    · apply AlgebraicIndependent.of_comp E.val
      have hc : (E.val ∘ fun i => f i.succ / f 0) = g := hg'
      rw [hc]; exact hg
    · rw [w579314, w533430 hD hτ, div_mul_cancel₀ _ w260546]

end w439130.w633140
