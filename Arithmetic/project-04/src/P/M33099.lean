import Mathlib
import P.M21031
import P.M13907
import P.M56058
import P.M59705
import P.M32849
import P.M57328
import P.M29465
import P.M74505
import P.M47083

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w703862

open NumberField IsDedekindDomain WeierstrassCurve.Affine

noncomputable section

theorem w111394 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (w683248 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Core.w034681 w (m : F) = 1 := by
  obtain ⟨_, _, _, w848249, w133273, _⟩ := w733392.G.w910201 F w
  refine le_antisymm (w848249 m).1 (not_lt.mp fun hlt => hm ?_)
  exact ((w133273 p hp w683248).2 m).mp ((w848249 m).2.mpr hlt)

theorem w278362 {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (w579066 : HeightOneSpectrum (𝓞 E)) (c : ℕ) (_hc : 0 < c)
    (hwc : ∀ x : E, Core.w034681 w (φ x) = Core.w034681 w579066 x ^ c) (p : ℕ) (w683248 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 E) ∈ w579066.asIdeal := by
  obtain ⟨_, _, _, w848249, _, _⟩ := w733392.G.w910201 F w
  obtain ⟨_, _, _, w503436, _, _⟩ := w733392.G.w910201 E w579066
  have h1 : Core.w034681 w (p : F) < 1 := by
    have := ((w848249 (p : ℤ)).2).mp (by simpa using w683248)
    simpa using this
  have h2 : Core.w034681 w579066 (p : E) < 1 := by
    have h3 := hwc (p : E)
    rw [map_natCast] at h3
    rw [h3] at h1
    by_contra w112245
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp w112245)))
  have := ((w503436 (p : ℤ)).2).mpr (by simpa using h2)
  simpa using this

theorem w923599 (w883164 : G.w022137)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq L]
    (ι : E →+* L) (w253539 : Fin 5 → E) (lL x1 w223984 : L) (h : (w651222 lL).toAffine.Nonsingular x1 w223984)
    (N : ℕ) (hN : 5 ≤ N) (w472461 : addOrderOf (Point.some x1 w223984 h) = N)
    (hy : ∀ i, ι (w253539 i) = w219778 lL (AddSubgroup.zmultiples (Point.some x1 w223984 h)) i)
    (p : ℕ) (hp : p.Prime) (w270758 : ¬ p ∣ 6 * N) (w704268 : ℕ) (hMp : w704268 < p)
    (s : L ≃+* L) (hs : s lL ≠ lL) (w : HeightOneSpectrum (𝓞 L)) (w683248 : (p : 𝓞 L) ∈ w.asIdeal)
    (hcong : w217070 w lL (s lL)) (w660186 : ∀ a : L, Core.w034681 w a ≤ 1 → Core.w034681 w (s a - a) < 1) :
    ∃ w579066 : HeightOneSpectrum (𝓞 (v574918 ι ((s : L →+* L).comp ι))),
      (p : 𝓞 (v574918 ι ((s : L →+* L).comp ι))) ∈ w579066.asIdeal ∧
      Real.log p ≤ Real.log (Core.w034681 w579066 (v574918.right ι ((s : L →+* L).comp ι) (w253539 0) -
        v574918.left ι ((s : L →+* L).comp ι) (w253539 0)))⁻¹ ∧
      ∀ k ≤ w704268, Core.v621234 w579066 (fun i => v574918.left ι ((s : L →+* L).comp ι) (w253539 i))
        (fun i => v574918.right ι ((s : L →+* L).comp ι) (w253539 i)) k := by
  set φ : L →+* L := (s : L →+* L) with hφ
  have hs' : φ lL ≠ lL := hs
  set τ : E →+* L := φ.comp ι with hτ
  obtain ⟨m, hm, hms⟩ := w733392.C.w082847 L L φ lL
  obtain ⟨h', hm'⟩ := hms x1 w223984 h
  have w719646 : addOrderOf (Point.some (φ x1) (φ w223984) h') = N := by
    rw [← hm', addOrderOf_injective m hm, w472461]
  have : Finite (AddSubgroup.zmultiples (Point.some x1 w223984 h)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, w472461]; omega)
  have hvs : ∀ i, w219778 (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ w223984) h')) i =
      φ (w219778 lL (AddSubgroup.zmultiples (Point.some x1 w223984 h)) i) := by
    intro i
    have := (w733392.F.w054536 L L φ lL m hms
      (AddSubgroup.zmultiples (Point.some x1 w223984 h))).2.1 i
    rw [AddMonoidHom.map_zmultiples, hm'] at this
    exact this
  have w954129 : ∀ m : ℤ, (p : ℤ) ∣ m → (p : ℤ) ∣ 6 * N → False := fun _ _ w911673 =>
    w270758 (by exact_mod_cast w911673)
  have w287166 : Core.w034681 w (2 * (N : L)) = 1 := by
    have := w111394 w p hp w683248 (2 * N) (fun hd => w270758 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨3, by ring⟩
      exact_mod_cast this))
    simpa using this
  have h3 : Core.w034681 w 3 = 1 := by
    have := w111394 w p hp w683248 3 (fun hd => w270758 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨2 * N, by ring⟩
      exact_mod_cast this))
    simpa using this
  have hfac : ∀ k ≤ w704268, Core.w034681 w (k.factorial : L) = 1 := by
    intro k hk
    have := w111394 w p hp w683248 (k.factorial : ℤ) (fun hd => by
      have : p ∣ k.factorial := by exact_mod_cast hd
      have := (hp.dvd_factorial).mp this
      omega)
    simpa using this
  have hl : Core.w034681 w lL = 1 := hcong.2.1
  have h1l : Core.w034681 w (1 - lL) = 1 := hcong.2.2.1
  have w721173 : Core.w034681 w (φ lL) = 1 := w329122 w hl (hcong.2.2.2 : Core.w034681 w (φ lL - lL) < 1)
  have w928712 : Core.w034681 w (1 - s lL) = 1 := by
    refine w329122 w h1l ?_
    rw [show 1 - s lL - (1 - lL) = -(s lL - lL) by ring, w219683]
    exact hcong.2.2.2
  obtain ⟨_, _, _, _, _, O, hO⟩ := w733392.G.w910201 L w
  have hint := w733392.C.w490559 L O lL N (by omega) ((hO _).2.mpr w287166) ((hO _).2.mpr hl)
    ((hO _).2.mpr h1l) (Point.some x1 w223984 h) (by rw [← w472461]; exact addOrderOf_nsmul_eq_zero _)
    (Point.some_ne_zero h)
  have hx1 : Core.w034681 w x1 ≤ 1 := (hO x1).1.mp hint.1
  have hy1 : Core.w034681 w w223984 ≤ 1 := (hO w223984).1.mp hint.2
  have w060663 : ∀ k ≤ w704268, Core.v621234 w (w219778 lL (AddSubgroup.zmultiples (Point.some x1 w223984 h)))
      (w219778 (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ w223984) h'))) k := fun k hk =>
    w733392.L.w465531 L w N k lL x1 w223984 (φ lL) (φ x1) (φ w223984) h h' hN w472461 w719646 w287166 h3 (hfac k hk)
      hl h1l w721173 w928712 (w660186 x1 hx1) (w660186 w223984 hy1) hs'
  obtain ⟨w579066, c, hc, hwc⟩ := w883164 (v574918 ι τ) L (algebraMap (v574918 ι τ) L) w
  have w726112 : (fun i => algebraMap (v574918 ι τ) L (v574918.left ι τ (w253539 i))) =
      w219778 lL (AddSubgroup.zmultiples (Point.some x1 w223984 h)) := funext hy
  have w674725 : (fun i => algebraMap (v574918 ι τ) L (v574918.right ι τ (w253539 i))) =
      w219778 (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ w223984) h')) := by
    funext i
    rw [hvs i, ← hy i]
    rfl
  have w404670 : ∀ k ≤ w704268, Core.v621234 w579066 (fun i => v574918.left ι τ (w253539 i)) (fun i => v574918.right ι τ (w253539 i)) k :=
    fun k hk => w733392.G.w374378 (v574918 ι τ) L (algebraMap (v574918 ι τ) L) w w579066 c hc hwc _ _ k
      (by rw [w726112, w674725]; exact w060663 k hk)
  have hmem := w278362 (algebraMap (v574918 ι τ) L) w w579066 c hc hwc p w683248
  refine ⟨w579066, hmem, ?_, w404670⟩
  set t := v574918.right ι τ (w253539 0) - v574918.left ι τ (w253539 0) with ht
  have hlt : Core.w034681 w579066 t < 1 := (w404670 0 (Nat.zero_le _)).2.2.1
  have w694920 : ι (w253539 0) = lL := by rw [hy 0]; rfl
  have w846707 : t ≠ 0 := by
    intro h0
    apply hs'
    have := congrArg (algebraMap (v574918 ι τ) L) h0
    rw [map_sub, map_zero, sub_eq_zero] at this
    have e1 : algebraMap (v574918 ι τ) L (v574918.right ι τ (w253539 0)) = s lL := by
      rw [← w694920]; rfl
    have e2 : algebraMap (v574918 ι τ) L (v574918.left ι τ (w253539 0)) = lL := w694920
    rw [e1, e2] at this
    exact this
  obtain ⟨_, _, w789047, _, w349498, _⟩ := w733392.G.w910201 (v574918 ι τ) w579066
  have w237598 := (w349498 p hp hmem).1
  have w187204 := w789047 t hlt
  have hpos : 0 < Core.w034681 w579066 t := AbsoluteValue.pos _ w846707
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have w744165 : (Ideal.absNorm w579066.asIdeal : ℝ) ≤ (Core.w034681 w579066 t)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hpos]
    exact w187204
  exact Real.log_le_log hp0 (w237598.trans w744165)

end

end w733392.F.w703862
