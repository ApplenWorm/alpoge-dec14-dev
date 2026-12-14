import Mathlib
import P.M18978
import P.M08777

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w688363

open WeierstrassCurve.Affine w733392.w556726.U

noncomputable section

theorem w343570 (l : ℂ) (L : PeriodPair) (h : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) :
    (∀ a b : ℂ, w474454 L l (a + b) = w474454 L l a + w474454 L l b) ∧
      (∀ z : ℂ, w474454 L l z = 0 ↔ z ∈ L.lattice) ∧ Function.Surjective (w474454 L l) :=
  w733392.w556726.w772494.w317708 l L h

theorem w004844 (l : ℂ) (L : PeriodPair) (h : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) (k : ℤ)
    (z : ℂ) : w474454 L l ((k : ℂ) * z) = k • w474454 L l z := by
  have := map_zsmul (w733392.w556726.w772494.w447192 l L (w343570 l L h).1) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem w378376 (l : ℂ) (L : PeriodPair) (h : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) (n : ℕ)
    (z : ℂ) : w474454 L l ((n : ℂ) * z) = n • w474454 L l z := by
  have := w004844 l L h n z
  rwa [Int.cast_natCast, natCast_zsmul] at this

theorem w030762 {l m : ℂ} (h : m = l) (L : PeriodPair) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (w733392.w651222 m).toAffine.Point) h) (w474454 L m z) = w474454 L l z := by
  subst h
  rfl

theorem w452586 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (L : PeriodPair)
    (P : (w733392.w651222 l).toAffine.Point) (w'' : ℂ) (hP : w454910 σ l P = w474454 L (σ l) w'') :
    w199170 σ l h P = w474454 L l w'' := by
  unfold w199170
  rw [hP]
  exact w030762 h L w''

theorem w289114 (L : PeriodPair) (w : ℂ) (m : ℤ) (hm : m ≠ 0)
    (hmw : (m : ℂ) * w ∈ L.lattice) : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h] at hmw
    simpa using hmw
  · rw [h] at hmw
    have := neg_mem hmw
    simpa using this

theorem w110912 (L : PeriodPair) (β : ℂ) (w814361 : β ≠ 0)
    (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (w : ℂ) (hw : β * w ∈ L.lattice) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (w859765 _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (w859765 _ L.ω₂_mem_lattice)
  have h1 : L.ω₁ ≠ 0 := w733392.w556726.w379089.w576296 L
  have h2 : L.ω₂ ≠ 0 := by
    have := L.indep.ne_zero 1
    simpa using this
  have hq : β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have e : (β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
      push_cast
      linear_combination (-(c : ℂ) * L.ω₁) * hab + (-(β - (a : ℂ)) * L.ω₁) * hcd
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd e (mul_ne_zero h1 h2)
  have hn : ((a * d - b * c : ℤ) : ℂ) * w ∈ L.lattice := by
    have hm1 : ((a + d : ℤ) : ℂ) * (β * w) ∈ L.lattice := by
      have := Submodule.smul_mem L.lattice (a + d) hw
      rwa [zsmul_eq_mul] at this
    have w304552 : β * (β * w) ∈ L.lattice := w859765 _ hw
    have := sub_mem hm1 w304552
    have e : ((a * d - b * c : ℤ) : ℂ) * w = ((a + d : ℤ) : ℂ) * (β * w) - β * (β * w) := by
      linear_combination w * hq
    rw [e]
    exact this
  by_cases w143865 : a * d - b * c = 0
  · have hb : β = ((a + d : ℤ) : ℂ) := by
      have : β * (β - ((a + d : ℤ) : ℂ)) = 0 := by
        rw [w143865] at hq
        push_cast at hq ⊢
        linear_combination hq
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e w814361
      · exact sub_eq_zero.mp e
    refine w289114 L w (a + d) ?_ (by rw [← hb]; exact hw)
    intro h0
    apply w814361
    rw [hb, h0]
    simp
  · exact w289114 L w _ w143865 hn

def w364974 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem w880578 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (w364974 L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [w364974]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [w364974]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem w304737 (l : ℂ) (L : PeriodPair) (h : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) :
    L.g₂ = 4 * (w733392.v150566 l ^ 2 / 3 - l) ∧
      L.g₃ = 4 * (w733392.v150566 l ^ 3 / 27 - L.g₂ * w733392.v150566 l / 12) := by
  have e := w733392.w556726.U.w777413 L l h
  have w033666 := congrArg WeierstrassCurve.a₄ e
  have w727708 := congrArg WeierstrassCurve.a₆ e
  simp only [w733392.w556726.U.w745393, w733392.w651222] at w033666 w727708
  constructor
  · linear_combination (-4) * w033666
  · linear_combination (-4) * w727708

theorem w385919 (σ : ℂ →+* ℂ) (l : ℂ) (hσ : σ l = l) (L : PeriodPair)
    (h : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨h2, h3⟩ := w304737 l L h
  have ha : σ (w733392.v150566 l) = w733392.v150566 l := by
    simp [w733392.v150566, hσ]
  have e2 : σ L.g₂ = L.g₂ := by
    rw [h2]
    simp [map_div₀, ha, hσ, map_ofNat]
  refine ⟨e2, ?_⟩
  rw [h3]
  simp [map_div₀, ha, e2, map_ofNat]

theorem w147027 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [w733392.w556726.w379089.w796638 L L' h 4, w733392.w556726.w379089.w796638 L L' h 6]
  exact ⟨rfl, rfl⟩

theorem w342617 (hG : w850929) : w309991 := by
  intro F l β hl w312551 w814361 L w117693 w859765 w hw σ hF
  have w644470 : σ l = l := hF l hl
  have w319248 : σ β = β := hF β w312551
  have hbw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  obtain ⟨N, hN, w226332⟩ := w110912 L β w814361 w859765 w hbw
  obtain ⟨L', hL'⟩ := w733392.w556726.w689455.w849066 L w N hN w226332
  have w302373 : w733392.w556726.w069397 L (w733392.v150566 (σ l)) = w733392.f (σ l) := by rw [w644470]; exact w117693
  obtain ⟨-, w441061, -⟩ := w343570 l L w117693
  obtain ⟨-, w759481, w765068⟩ := w343570 (σ l) L w302373
  obtain ⟨w'', hw''⟩ := w765068 (w454910 σ l (w474454 L l w))
  have w448055 : (N : ℂ) * w'' ∈ L.lattice := by
    rw [← w759481, w378376 (σ l) L w302373 N w'', hw'', ← map_nsmul, ← w378376 l L w117693 N w,
      (w441061 _).2 w226332, map_zero]
  obtain ⟨L'', w382636⟩ := w733392.w556726.w689455.w849066 L w'' N hN w448055
  obtain ⟨e2, w694113⟩ := hG σ l L L w117693 w302373 w N hN w226332 L' hL' w'' hw'' L'' w382636
  have hb' : β⁻¹ ≠ 0 := inv_ne_zero w814361
  have w836084 : L'.lattice = (w364974 L β⁻¹ hb').lattice := by
    ext z
    rw [hL' z, w880578, inv_inv, ← hw z]
  obtain ⟨f2, w207706⟩ := w147027 L' _ w836084
  obtain ⟨s2, w624511⟩ := w733392.w556726.w175701 L (w364974 L β⁻¹ hb') β⁻¹ hb' rfl rfl
  obtain ⟨t2, w823203⟩ := w385919 σ l w644470 L w117693
  have w119982 : L''.lattice = L'.lattice := by
    refine w099071.J.w056848 L'' L' ?_ ?_
    · rw [e2, f2, s2, map_mul, map_pow, map_inv₀, map_inv₀, w319248, t2]
    · rw [w694113, w207706, w624511, map_mul, map_pow, map_inv₀, map_inv₀, w319248, w823203]
  have w251256 : w'' ∈ L'.lattice := by
    rw [← w119982]
    exact (w382636 w'').2 ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (hL' w'').1 w251256
  rw [w452586 σ l (hF l hl) L (w474454 L l w) w'' hw''.symm]
  obtain ⟨w081924, -, -⟩ := w343570 l L w117693
  have e : w'' = (k : ℂ) * w + (w'' - (k : ℂ) * w) := by ring
  rw [e, w081924, w004844 l L w117693, (w441061 _).2 hk, add_zero]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩

end

end w099071.G.w688363

namespace w099071.G

theorem w495384 (hG : w850929) : w309991 := w688363.w342617 hG

end w099071.G
