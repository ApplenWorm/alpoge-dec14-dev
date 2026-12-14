import Mathlib
import P.M18978
import P.M52327
import P.M06559
import P.M28746
import P.M07961
import P.M61209
import P.M08667

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w295766

noncomputable section

theorem w481524 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (w733392.w176945 A B m : ℝ) ≤ (w733392.w176945 A B n : ℝ) := by
  unfold w733392.w176945
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem w493165 : w099071.G.w792351 := by
  intro A B hA hU F hF x y N hx hy w641499 hR
  obtain ⟨τ, τ', hτ', rfl, rfl⟩ := hR
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have w291209 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, w308160, w239942, hlj, F', w528654, w475074, w249712, w455903⟩ := w099071.G.w300893 F hF (w796585 τ) hx
  obtain ⟨L, -, hc⟩ := w733392.w556726.w708189 l w308160 w239942
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : w099071.P.w289135 (w733392.w556726.w379089.w951001 1 τ hτ) = w796585 τ := by
    rw [w099071.G.w046542.w635622, div_one, w099071.w018188]
  have w005394 : w099071.P.w289135 L = w796585 τ := (w099071.J.w714718.2.1 L l hc).trans hlj
  obtain ⟨s, hs, w068228⟩ := w099071.J.w714718.2.2 _ L (hj0.trans w005394.symm)
  have w544183 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((w733392.w556726.w379089.w951001 1 τ hτ).lattice : Set ℂ) := by
      rw [w068228]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s w291209
  have w226332 : (N : ℂ) * (s / N) ∈ L.lattice := (w544183 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have w159613 : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk w368782
    obtain ⟨m, n, e⟩ := (w544183 _).1 w368782
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have w694113 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := w099071.J.w318337.w609855 τ w694113
    have hk' : (k : ℤ) = N * m := by linarith
    have w990699 : (0 : ℤ) < N := by exact_mod_cast hN
    have w881811 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := w733392.w556726.w689455.w849066 L (s / N) N hN w226332
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have w928854 : (w733392.w556726.w379089.w951001 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (w544183 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (w544183 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have w294341 : w099071.P.w289135 L' = w796585 τ' := by
    rw [← w099071.G.w046542.w484555 _ _ w928854, w099071.G.w046542.w635622, hq, w099071.w018188]
  have w458211 : ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra w713276
    have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
      rintro ⟨n, rfl⟩; exact w713276 ⟨n, rfl⟩
    exact w641499 (w005394 ▸ (w099071.J.w346536 _).2 ⟨L, rfl, β, hβ', hβ⟩)
  have hstab := w099071.G.w295766.w775686 w099071.G.w186251 F' l w475074 L hc w458211 (s / N) N hN w226332 L' hL'
    (by rw [w294341]; exact w528654 hy)
  have hao : addOrderOf (w474454 L l (s / N)) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(w099071.G.w046542.w378376 l L hc _ N).1 w226332,
      fun m hm hm0 h => ?_⟩
    exact absurd (w159613 m hm0 ((w099071.G.w046542.w378376 l L hc _ m).2 h)) (not_le.2 hm)
  set lF : F' := ⟨l, w475074⟩
  have hst : w733392.w434398 (w733392.w651222 lF) N :=
    w099071.G.w028583 F' w249712 lF w308160 w239942 (w474454 L l (s / N)) N hN hao (fun σ hσ => hstab σ hσ)
  have w537968 : (w733392.w651222 (lF : ℂ)).c₄ ^ 3 / (w733392.w651222 (lF : ℂ)).Δ = w796585 τ := hlj
  have hno : w613089 (w733392.w651222 lF) := w099071.G.w986812 F' w249712 lF (by rw [w537968]; exact w641499)
  have : NumberField F' := {}
  have hΔ : (w733392.w651222 lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F' ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, w099071.G.w295766.w038945, (w469217 _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 w239942
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w308160)) (pow_ne_zero _ this) e
  have : (w733392.w651222 lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := w099071.G.w774594 A B hA hU F' (w733392.w651222 lF) N hno hst
  refine htop.trans ?_
  unfold w778853
  have hk := w481524 (by linarith : (0 : ℝ) ≤ A) B w455903
  have h0 : (0 : ℝ) ≤ (w733392.w176945 A B (Module.finrank ℚ F') : ℝ) := Nat.cast_nonneg _
  have w323608 : (0 : ℝ) ≤ w733392.w602400 := by unfold w733392.w602400; norm_num
  have h1 := pow_le_pow_left₀ h0 hk (w733392.w456038 + 2)
  have h2 : 2 * w733392.w602400 * (w733392.w176945 A B (Module.finrank ℚ F') : ℝ) ^ (w733392.w456038 + 2) ≤
      2 * w733392.w602400 * (w733392.w176945 A B (6 * Module.finrank ℚ F) : ℝ) ^ (w733392.w456038 + 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := Real.rpow_le_rpow (mul_nonneg (by linarith) (pow_nonneg h0 _)) h2
    (by linarith : (0 : ℝ) ≤ 2 * w733392.w602400)
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg _))

end

end w099071.G.w295766

namespace w099071.G

theorem w847240 : w792351 := w295766.w493165

end w099071.G
