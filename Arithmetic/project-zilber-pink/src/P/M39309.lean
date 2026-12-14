import Mathlib
import P.M18978
import P.M72305
import P.M29465

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w046542

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w093421 (L : PeriodPair) (c : ℂ) :
    (w733392.w556726.w069397 L c).coeff 1 = c ^ 2 / 3 - L.g₂ / 4 ∧
      (w733392.w556726.w069397 L c).coeff 0 = c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 := by
  have e : w733392.w556726.w069397 L c = X ^ 3 + C (3 * (c / 3)) * X ^ 2 +
      C (3 * (c / 3) ^ 2 - L.g₂ / 4) * X +
      C ((c / 3) ^ 3 - (c / 3) * (L.g₂ / 4) - L.g₃ / 4) := by
    simp only [w733392.w556726.w069397, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have k : ∀ a b d : ℂ, (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 1 = b ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 0 = d := fun a b d => by
    constructor <;> simp [coeff_X, coeff_C, coeff_X_pow]
  rw [e, (k _ _ _).1, (k _ _ _).2]
  constructor <;> ring

theorem w304737 (σ : ℂ →+* ℂ) (L L' : PeriodPair) (c : ℂ)
    (h : w733392.w556726.w069397 L' (σ c) = (w733392.w556726.w069397 L c).map σ) :
    L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [coeff_map, (w093421 L c).1, (w093421 L c).2, (w093421 L' (σ c)).1,
    (w093421 L' (σ c)).2, map_sub, map_div₀, map_pow, map_mul, map_ofNat] at h1 h0
  have e2 : L'.g₂ = σ L.g₂ := by linear_combination (-4) * h1
  refine ⟨e2, ?_⟩
  rw [e2] at h0
  linear_combination (-4) * h0

theorem w374214 (l : ℂ) (L L' : PeriodPair) (hc : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) (w : ℂ)
    (hL' : w498123 L L' w) :
    w733392.w556726.U.w711415 L L' (w733392.v150566 l) (w733392.w651222 l) = AddSubgroup.zmultiples (w474454 L l w) := by
  obtain ⟨w081924, w441061, -⟩ := w733392.w556726.w772494.w317708 l L hc
  have hk : ∀ k : ℤ, w474454 L l ((k : ℂ) * w) = k • w474454 L l w := by
    intro k
    have := map_zsmul (w733392.w556726.w772494.w447192 l L w081924) k w
    rw [zsmul_eq_mul] at this
    exact this
  rw [w733392.w556726.w772494.w033297 l L L' w081924]
  ext T
  rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk'⟩ := (hL' z).1 hz
    refine ⟨k, ?_⟩
    have e : z = (z - (k : ℂ) * w) + (k : ℂ) * w := by ring
    change k • w474454 L l w = w733392.w556726.U.w582343 L (w733392.v150566 l) (w733392.w651222 l) z
    rw [e, w081924, (w441061 _).2 hk', zero_add]
    exact (hk k).symm
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℂ) * w, (hL' _).2 ⟨k, by simp⟩, ?_⟩
    exact hk k

theorem w958474 (l : ℂ) (L : PeriodPair) (hc : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) (w : ℂ)
    (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) : IsOfFinAddOrder (w474454 L l w) := by
  obtain ⟨w081924, w441061, -⟩ := w733392.w556726.w772494.w317708 l L hc
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, ?_⟩
  have := map_nsmul (w733392.w556726.w772494.w447192 l L w081924) N w
  rw [nsmul_eq_mul] at this
  change N • w733392.w556726.U.w582343 L (w733392.v150566 l) (w733392.w651222 l) w = 0
  rw [← (w441061 _).2 hw]
  exact this.symm

theorem w352532 : w099071.G.w850929 := by
  intro σ l L w046264 hc hs w N hN hw L' hL' w'' hw'' L'' w382636
  have w734074 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have w068228 : w046264.lattice ≤ L''.lattice := fun z hz => (w382636 z).2 ⟨0, by simpa using hz⟩
  have h1 := w733392.w556726.w648934 l L L' hc w734074
  have h2 := w733392.w556726.w648934 (σ l) w046264 L'' hs w068228
  rw [w374214 l L L' hc w hL'] at h1
  rw [w374214 (σ l) w046264 L'' hs w'' w382636, hw'', ← AddMonoidHom.map_zmultiples] at h2
  have : Finite (AddSubgroup.zmultiples (w474454 L l w)) :=
    (w958474 l L hc w N hN hw).finite_zmultiples
  have w573381 := (w733392.F.w984203 ℂ ℂ σ l (w454910 σ l) (w950571 σ l)
    (AddSubgroup.zmultiples (w474454 L l w))).2.2.2.2
  have ha : w733392.v150566 (σ l) = σ (w733392.v150566 l) := by simp [w733392.v150566]
  refine w304737 σ L' L'' (w733392.v150566 l) ?_
  rw [← ha, h2, h1]
  convert w573381 using 2

end

end w099071.G.w046542

namespace w099071.G

theorem w186251 : w850929 := w046542.w352532

end w099071.G
