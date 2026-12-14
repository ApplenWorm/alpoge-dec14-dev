module
public import P.M91504
public import P.M04437

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w200861
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w788179 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : w354910 L) (b : ι → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.w323743 m s₀ (E.P ^ e) → E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ s₀ → E.w328791 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (b z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
          (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.w293067 s₀ _ (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, w253493⟩ := w541013.w722392 (L := L) (κ + 1) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ w795422 _ hF0 _ w203289 w287449 w172889 w221876 hR1 hRb hS hS'
    hU => ?_⟩
  have w378510 : E.w323743 m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, w287449.2.2.2.2⟩
  have hS2 : E.v886155 m r (E.P ^ e * E.Υ ^ 2) := w302271.w597114 E hS hS'
  have hJ1 := w302271.w938116 E w795422 X Y H H' T hU
  have hJ2 := w302271.w537632 E w795422 X Y H H' T hU
  have w347133 : ∀ i, E.w323743 m (w302271.w975834 s₁ s₀ b i)
      (w302271.w814766 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact w203289
    · exact w378510
    · exact w172889 z
  have w925322 : ∀ i, E.w323743 m (w302271.w975834 s₁ s₀ b i)
      (w302271.w814766 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact w287449
    · exact w378510
    · exact w172889 z
  rw [w302271.w998972 E m s₁ s₀ b _ _ _ _ _ T w347133 hJ1, w302271.w998972 E m s₁ s₀ b _ _ _ _ _ T w925322 hJ2]
  refine w253493 E hE m r _ _ _ _ _ (w302271.v728609 E hcard) w347133 w925322 ?_ ?_ ?_ hJ1 hJ2 ?_
  · rintro (_ | _ | z)
    · exact hR1
    · exact w221876
    · exact hRb z
  · rintro (_ | _ | z)
    · exact hS2
    · exact hS'
    · exact hS
  · rintro (_ | _ | z)
    · exact hS'
    · exact hS'
    · exact hS
  · intro i
    have h0 : (fun o => E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e) (E.w947723 X Y)
        (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
        E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e) (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o) = fun _ => False := by
      funext o
      simp only [w302271.w180589 E w795422 X Y H H' T i o, ne_eq, not_true_eq_false]
    rw [h0]
    have hτ : 0 < E.sc.τ := E.sc.w282656
    simp only [v780494, Set.ofPred_false, measureReal_empty]
    linarith

end w920300.w541013.w200861

end
