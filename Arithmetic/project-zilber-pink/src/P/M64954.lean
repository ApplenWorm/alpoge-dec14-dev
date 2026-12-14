import Mathlib
import P.M52803
import P.M39547
import P.M74505

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w115251

open NumberField IsDedekindDomain

theorem w404486 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c = 1 ↔ t = 1 :=
  pow_eq_one_iff_of_nonneg ht hc.ne'

theorem w692143 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c < 1 ↔ t < 1 :=
  pow_lt_one_iff_of_nonneg ht hc.ne'

theorem w563719 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c ≤ 1 ↔ t ≤ 1 :=
  pow_le_one_iff_of_nonneg ht hc.ne'

theorem w606544 {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (φ : E →+* L) (w : HeightOneSpectrum (𝓞 L)) (w579066 : HeightOneSpectrum (𝓞 E)) (c : ℕ)
    (hc : 0 < c) (hwc : ∀ x : E, Core.w034681 w (φ x) = Core.w034681 w579066 x ^ c) (p : ℕ)
    (w683248 : (p : 𝓞 L) ∈ w.asIdeal) : (p : 𝓞 E) ∈ w579066.asIdeal := by
  obtain ⟨_, _, _, w229907, _, _⟩ := w733392.G.w910201 L w
  obtain ⟨_, _, _, w370334, _, _⟩ := w733392.G.w910201 E w579066
  have h1 : Core.w034681 w ((p : ℤ) : L) < 1 := ((w229907 (p : ℤ)).2).mp (by simpa using w683248)
  have h2 : Core.w034681 w579066 ((p : ℤ) : E) < 1 := by
    have h3 := hwc ((p : ℤ) : E)
    rw [map_intCast] at h3
    rw [h3] at h1
    exact (w692143 (AbsoluteValue.nonneg _ _) hc).1 h1
  simpa using ((w370334 (p : ℤ)).2).mpr h2

theorem w617290 : ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L]
    [NumberField L] [IsGalois ℚ L] (ι : F →+* L),
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (w064696 lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (v574918 ι τ)),
          (p : 𝓞 (v574918 ι τ)) ∈ w.asIdeal ∧ w217070 w (v574918.left ι τ lam) (v574918.right ι τ lam) ∧
          ∀ a : F, Core.w034681 w (v574918.left ι τ a) ≤ 1 →
            Core.w034681 w (v574918.right ι τ a - v574918.left ι τ a) < 1) := by
  intro F _ _ lam L _ _ _ ι p hp hp2 hdvd
  rcases w733392.F.w202810 F lam L ι p hp hp2 hdvd with ⟨v, w710571, w573381⟩ | ⟨s, hs, w, w683248, hcong, w660186⟩
  · left
    obtain ⟨w579066, c, hc, hwc⟩ := w733392.G.w864986 F L ι v
    obtain ⟨w203289, _, _, _, w503267, _⟩ := w733392.G.w910201 F w579066
    have hp0 := w606544 ι v w579066 c hc hwc p w710571
    refine ⟨w579066, hp0, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_not] at hno
      have e1 : Core.w034681 w579066 lam = 1 := (w203289 lam).2 hno.1
      have e2 : Core.w034681 w579066 (1 - lam) = 1 := (w203289 _).2 hno.2
      rcases w573381 with h | h
      · exact h (by rw [hwc, e1, one_pow])
      · exact h (by rw [← map_one ι, ← map_sub, hwc, e2, one_pow])
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (w503267 p hp hp0).1
  · right
    set τ : F →+* L := (s : L →+* L).comp ι with hτ
    refine ⟨τ, hs, ?_⟩
    obtain ⟨w579066, c, hc, hwc⟩ := w733392.G.w864986 (v574918 ι τ) L (algebraMap (v574918 ι τ) L) w
    have hl : ∀ a : F, algebraMap (v574918 ι τ) L (v574918.left ι τ a) = ι a := fun _ => rfl
    have hr : ∀ a : F, algebraMap (v574918 ι τ) L (v574918.right ι τ a) = s (ι a) := fun _ => rfl
    have hnn : ∀ y : v574918 ι τ, 0 ≤ Core.w034681 w579066 y := fun _ => AbsoluteValue.nonneg _ _
    have hdiff : ∀ a : F, algebraMap (v574918 ι τ) L (v574918.right ι τ a - v574918.left ι τ a) = s (ι a) - ι a :=
      fun a => by rw [map_sub, hl, hr]
    refine ⟨w579066, w606544 _ w w579066 c hc hwc p w683248, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hcong.1
      rw [show (2 : L) = algebraMap (v574918 ι τ) L 2 from (map_ofNat _ 2).symm, hwc] at h
      exact (w404486 (hnn _) hc).1 h
    · have h := hcong.2.1
      rw [← hl, hwc] at h
      exact (w404486 (hnn _) hc).1 h
    · have h := hcong.2.2.1
      rw [← hl, ← map_one (algebraMap (v574918 ι τ) L), ← map_sub, hwc] at h
      exact (w404486 (hnn _) hc).1 h
    · have h := hcong.2.2.2
      rw [← hdiff, hwc] at h
      exact (w692143 (hnn _) hc).1 h
    · intro a ha
      have h1 : Core.w034681 w (ι a) ≤ 1 := by
        rw [← hl, hwc]
        exact (w563719 (hnn _) hc).2 ha
      have h2 := w660186 (ι a) h1
      rw [← hdiff, hwc] at h2
      exact (w692143 (hnn _) hc).1 h2

end w733392.F.w115251
